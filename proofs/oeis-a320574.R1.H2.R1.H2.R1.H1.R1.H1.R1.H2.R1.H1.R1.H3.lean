import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Credit: @huurou
-- The D4 normalization and several certificate-soundness lemmas are adapted
-- from @chenyangsu's merged proof proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean
-- (commit 4a8958001e46ec01c28d3bbacac25bc3aa56a65e).
-- The compressed mask verifier from @huurou's n=16 proof (PR #324176)
-- is extended here to n=18, with branching on occupied individual cells.
-- The reduction defining this hypothesis is by @mathceo.

namespace Swap18

open Finset Equiv

/-! ### Part 1: Color set and D4 symmetry reductions -/

private def colors (n : ℕ) (τ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((τ p.1 : ℤ) - τ p.2) ^ 2)

private def GoodSwap (n : ℕ) (σ : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  x ≠ y ∧
  (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
  4 ≤ (colors n (σ * Equiv.swap x y) \ colors n σ).card

private def HasGoodSwap (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, GoodSwap n σ x y

private def CentralSym (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (σ i.rev).val = n - 1 - (σ i).val

private lemma centralSym_of_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) : CentralSym n σ := by
  intro i
  have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => (τ i.rev).val) h
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev] at h1
  omega

private lemma centralSym_rev_mul {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * (Fin.revPerm * σ) * Fin.revPerm = Fin.revPerm * σ := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp
  calc Fin.revPerm * (Fin.revPerm * σ) * Fin.revPerm
      = (Fin.revPerm * Fin.revPerm) * (σ * Fin.revPerm) := by group
    _ = σ * Fin.revPerm := by rw [hrr, one_mul]
    _ = (Fin.revPerm * Fin.revPerm) * (σ * Fin.revPerm) := by rw [hrr, one_mul]
    _ = Fin.revPerm * (Fin.revPerm * σ * Fin.revPerm) := by group
    _ = Fin.revPerm * σ := by rw [h]

private lemma centralSym_inv {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * σ⁻¹ * Fin.revPerm = σ⁻¹ := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp
  have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
    inv_eq_of_mul_eq_one_right hrr
  calc Fin.revPerm * σ⁻¹ * Fin.revPerm
      = Fin.revPerm⁻¹ * σ⁻¹ * Fin.revPerm⁻¹ := by rw [hinv]
    _ = (Fin.revPerm * σ * Fin.revPerm)⁻¹ := by group
    _ = σ⁻¹ := by rw [h]

private lemma colors_rev_mul (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    colors n (Fin.revPerm * τ) = colors n τ := by
  ext d
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    have h1 : (τ p.1).val < n := (τ p.1).isLt
    have h2 : (τ p.2).val < n := (τ p.2).isLt
    have hc1 : (((n - ((τ p.1).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.1).val : ℤ) := by omega
    have hc2 : (((n - ((τ p.2).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.2).val : ℤ) := by omega
    rw [hc1, hc2]
    ring
  · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    have h1 : (τ p.1).val < n := (τ p.1).isLt
    have h2 : (τ p.2).val < n := (τ p.2).isLt
    have hc1 : (((n - ((τ p.1).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.1).val : ℤ) := by omega
    have hc2 : (((n - ((τ p.2).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.2).val : ℤ) := by omega
    rw [hc1, hc2]
    ring

private lemma colors_inv (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    colors n τ⁻¹ = colors n τ := by
  ext d
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at hab ⊢
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hab (τ⁻¹.injective h)) with hlt | hgt
    · refine ⟨(τ⁻¹ a, τ⁻¹ b), hlt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      ring
    · refine ⟨(τ⁻¹ b, τ⁻¹ a), hgt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      ring
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at hab ⊢
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hab (τ.injective h)) with hlt | hgt
    · refine ⟨(τ a, τ b), hlt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      ring
    · refine ⟨(τ b, τ a), hgt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      ring

private lemma hasGoodSwap_rev_mul {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : HasGoodSwap n (Fin.revPerm * σ)) : HasGoodSwap n σ := by
  obtain ⟨x, y, hxy, hrev, hcard⟩ := h
  refine ⟨x, y, hxy, hrev, ?_⟩
  rw [mul_assoc, colors_rev_mul, colors_rev_mul] at hcard
  exact hcard

private lemma hasGoodSwap_inv {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ)
    (h : HasGoodSwap n σ⁻¹) : HasGoodSwap n σ := by
  obtain ⟨x, y, hxy, hrev, hcard⟩ := h
  refine ⟨σ⁻¹ x, σ⁻¹ y, fun heq => hxy (σ⁻¹.injective heq), ?_, ?_⟩
  · intro i hi hri
    have hcomm_sig : ∀ u : Fin n, (σ u).rev = σ u.rev := fun u => by
      have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => τ u.rev) hsym
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev] at h1
      exact h1
    have hsi : σ i = x ∨ σ i = y := by
      rcases hi with rfl | rfl <;> simp
    have hsri : (σ i).rev = x ∨ (σ i).rev = y := by
      rw [hcomm_sig]
      rcases hri with h1 | h1 <;> [left; right] <;> [rw [h1]; rw [h1]] <;> simp
    exact hrev (σ i) hsi hsri
  · have hswap : (σ * Equiv.swap (σ⁻¹ x) (σ⁻¹ y))⁻¹ = σ⁻¹ * Equiv.swap x y := by
      ext t
      simp only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
      by_cases htx : t = x
      · subst htx; simp
      · by_cases hty : t = y
        · subst hty; simp
        · have h1 : σ⁻¹ t ≠ σ⁻¹ x := fun e => htx (σ⁻¹.injective e)
          have h2 : σ⁻¹ t ≠ σ⁻¹ y := fun e => hty (σ⁻¹.injective e)
          simp [Equiv.swap_apply_of_ne_of_ne, htx, hty, h1, h2]
    rw [← colors_inv n (σ * Equiv.swap (σ⁻¹ x) (σ⁻¹ y)), ← colors_inv n σ, hswap]
    exact hcard

private lemma wlog_d4 {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (σ : Equiv.Perm (Fin n))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ)
    (hmain : ∀ τ : Equiv.Perm (Fin n), CentralSym n τ →
      (τ ⟨0, by omega⟩).val < n / 2 →
      (τ ⟨0, by omega⟩).val ≤ (τ⁻¹ ⟨0, by omega⟩).val →
      (τ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - (τ ⟨0, by omega⟩).val →
      HasGoodSwap n τ) : HasGoodSwap n σ := by
  let a := min (σ ⟨0, by omega⟩).val (n - 1 - (σ ⟨0, by omega⟩).val)
  let b := min (σ⁻¹ ⟨0, by omega⟩).val (n - 1 - (σ⁻¹ ⟨0, by omega⟩).val)
  suffices hstep : ∀ ρ : Equiv.Perm (Fin n), Fin.revPerm * ρ * Fin.revPerm = ρ →
      min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) ≤
      min (ρ⁻¹ ⟨0, by omega⟩).val (n - 1 - (ρ⁻¹ ⟨0, by omega⟩).val) →
      HasGoodSwap n ρ by
    by_cases hab : a ≤ b
    · exact hstep σ hsym hab
    · apply hasGoodSwap_inv hsym
      apply hstep σ⁻¹ (centralSym_inv hsym)
      simp only [inv_inv]
      dsimp only [a, b] at hab
      omega
  intro ρ hρsym hρle
  have hρ_inv_rev : ∀ u : Fin n, (((Fin.revPerm * ρ : Equiv.Perm (Fin n))⁻¹) u).val = n - 1 - (ρ⁻¹ u).val := by
    intro u
    have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
      inv_eq_of_mul_eq_one_right (by ext i; simp)
    have h1 : ((Fin.revPerm * ρ : Equiv.Perm (Fin n))⁻¹) u = ρ⁻¹ u.rev := by
      rw [mul_inv_rev, hinv, Equiv.Perm.mul_apply, Fin.revPerm_apply]
    rw [h1]
    exact centralSym_of_eq (centralSym_inv hρsym) u
  by_cases hlt : (ρ ⟨0, by omega⟩).val < n / 2
  · have hmin1 : min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) = (ρ ⟨0, by omega⟩).val := by
      obtain ⟨m, rfl⟩ := heven; omega
    rw [hmin1] at hρle
    have hleL := le_trans hρle (Nat.min_le_left _ _)
    have hleR := le_trans hρle (Nat.min_le_right _ _)
    have hlt1 := (ρ⁻¹ ⟨0, by omega⟩).isLt
    exact hmain ρ (centralSym_of_eq hρsym) hlt hleL (by omega)
  · apply hasGoodSwap_rev_mul
    let τ := Fin.revPerm * ρ
    have hτ0 : (τ ⟨0, by omega⟩).val = n - 1 - (ρ ⟨0, by omega⟩).val := by
      simp only [τ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]; omega
    have hτ0_lt : (τ ⟨0, by omega⟩).val < n / 2 := by
      obtain ⟨m, rfl⟩ := heven; have := (ρ ⟨0, by omega⟩).isLt; omega
    have hτ_inv0 : (τ⁻¹ ⟨0, by omega⟩).val = n - 1 - (ρ⁻¹ ⟨0, by omega⟩).val := hρ_inv_rev ⟨0, by omega⟩
    have hmin1 : min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) = (τ ⟨0, by omega⟩).val := by
      obtain ⟨m, rfl⟩ := heven; have := (ρ ⟨0, by omega⟩).isLt; omega
    rw [hmin1] at hρle
    have hleL := le_trans hρle (Nat.min_le_left _ _)
    have hleR := le_trans hρle (Nat.min_le_right _ _)
    have hle1 := (ρ⁻¹ ⟨0, by omega⟩).isLt
    exact hmain τ (centralSym_of_eq (centralSym_rev_mul hρsym)) hτ0_lt (by omega) (by omega)

/-! ### Part 2: Pure Nat certificate verifier and soundness proof -/

private def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

private def sqDist (a b c d : Nat) : Nat :=
  absDiff a b * absDiff a b + absDiff c d * absDiff c d

private lemma sqDist_comm (a b c d : Nat) : sqDist a b c d = sqDist b a d c := by
  have habs : ∀ x y : Nat, absDiff x y = absDiff y x := fun x y => by
    unfold absDiff; split_ifs <;> omega
  unfold sqDist
  rw [habs a b, habs c d]

private lemma sqDist_cast_eq (a b c d : Nat) :
    (sqDist a b c d : ℤ) = ((a : ℤ) - b) ^ 2 + ((c : ℤ) - d) ^ 2 := by
  have hsq : ∀ x y : Nat, ((absDiff x y : Nat) : ℤ) * ((absDiff x y : Nat) : ℤ) = ((x : ℤ) - y) ^ 2 := by
    intro x y
    unfold absDiff
    split_ifs with h
    · have h1 : ((y - x : Nat) : ℤ) = (y : ℤ) - x := by omega
      rw [h1]; ring
    · have h1 : ((x - y : Nat) : ℤ) = (x : ℤ) - y := by omega
      rw [h1]; ring
  unfold sqDist
  push_cast
  rw [hsq a b, hsq c d]

private lemma absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  split_ifs <;> omega

private lemma absDiff_lt {n a b : Nat} (ha : a < n) (hb : b < n) : absDiff a b < n := by
  unfold absDiff
  split_ifs <;> omega

-- Possible old legs: two fixed rooks, one fixed and one free, or two free rooks.


-- Each leg is stored in five bits and each distance in a 64-bit field.
private def factorTable18 : Array Nat := #[
  1967664532622740684510796968947063453343527811563156852687968203675459452381348940955971152137089606000029889314837227780832906848445306072457783107010011387661221696476856577788719669276597773388597596559925055015213404661427908773678902254390826319740928,
  2028149897698559802574529440614984712235932124694781270830158181321324837636981403728333070402771152126611347626711221924696882757089774156255540176156732882828498004896647854985810894483995218938278849797928178631562790764257629555163089524092498379538432,
  2996860822740975365313994807171536124184594952193453592638341621198936670712177674930591848070533904644597778829672152861455876588830317792080261211775699151292183467148061826832840942163552522334088456418694313612340101781309769821564050472261544365260932,
  4873797307749987372729193068616717689189516294059173818113357597199841231907377735939090736735050970918931496174500881431930367646398294311334723455022936719761238705797801975014354588103627513060111469174229276422700652608547015593604265428718430774624256,
  781258644039771842680862059254562060134373371273144221239015352017767696534871332100742712631689325128828357469024549921819822226645590486880825419734161372644946717193693980344390343920791406510080,
  491881285426466488759536648843159707514950019449012567988396210077933846586248383840002507874088434829982073620780920537919410479298402168212116617975149052672035818845036020190725372987197471465732,
  3117831552892613601441459750507378641969403578456702428923493199260122794989710845572119601968409753923738965077304898353278997959479373242300977569947324204455529571225319421466674008041576837820965804250589840422473321628587179790643731533899640933974016,
  2311423822417787162410745128228932641967807081572313314213964458167237056052587832363669356176754152529280546513652384696584168374912211614012005644063439982400959861824323142585197120855079187630432100789838934731274529196479142791579231994738825500515184410624,
  35292069647000232176938974929413424452000111520928417826631895734523099350537746308808400641397349597027622436969525005338979639702404413642264117840525970577019300824938165829896,
  5963478962944041171596123378509111618922987747821094976205593071512232857834662681581093626340747867124935770030175220553083561704227212034235801413780090726981227720994814937109709129346298273899464501406055494491400298251209856927300204741138077951459328,
  2270091358001836274829459327286669747805549377221279164974389507661619390266260200538898368353940262257379405456674025593579282424277086078842799912463937301196211955566870127606467706680979651890875944819445416477316057227014518128251647418319812648120708,
  37514564814395749691570484737234791989435789361831995544571127958929145383630433835107402853769100629486413180940322795814165900765427257927632874294273429463272384330523020511682756608,
  3388755334774283739784624006872103607186861523255584264794370761653864270356880035623839181355462607799280952352110100493332153921866238181828313552017063333425690256542477257027010736113979749510252400145170323921806230356691446238843115083886356904088719851520,
  5360587855309201702521422156200971586181945364019963009875197576725723755815240290443549883073468081909048890064039136394862958601814441567947882498952657766109969443437931045949403759960511555496241097344353984803113768271833671561696961875354542886641734005128,
  520788909179720717690467326434271232722033173696575642324370874667261604366517496528140506911098183949912475079922984888901756459536043831822238811772897651823375862939133684547424908379418190151680,
  858746570937627622295045801356581215714380111899628940263988944972816498908774551130998286403821602638037734487430469463554328966059665243266747723183159706192331359789588288247668475746471078275888185344,
  9777837298037884304490252373067396007825234744684159845296840874463638880417807076782292979863181649738058463575008468946392811338837417566776586480110169695913358757267063488941874067506517642484948437764856686030577476807481815911686416589336474332168192,
  44702744092650386590629286151612052774139675167902129157907670821286337362980337730095116529667197344662381972347236070937801534811753052406957703632736992223071644318558840832516,
  530424783764138793924003969707110169145353678637209489968285857575687380611175992607832476860588958882299972719934724009997824375879732197175152884883145933652841435155876570640496258199801680626060,
  10746548223080299867229717739623947419773897572182832167106027348661272452784903777130465888351585765608115488309432554335358268514163588461095049421414335501441833611212873453973549290186234147437270960987747659622542297942683984729072751671996430120124416,
  480092598158202523769541798125479825487375520062252987425600435879159776558529135676891153594348145985470984,
  1716841841970614438579454234053413925265996994049125853317019565292979346145458091864788484985915540365303322450234049121166762793804383105349213566720894646563684518461762314075600396274866224889856,
  12623484708089311874644916001069128984778818914048552392579731641234373103343458448260373743974445519950128513833059915614112722681363560055398859023626876969709285250345385129549595788765804260198696420072128317454579081343750798949259511292354876707700736,
  93331363647883361450400928819368965395706990240087793850771264531935232380075332736054745522465369242049629300964320260400934352520824209302468365013254783101547404248006845792256,
  2015855075168337868818759338747799618116855598364445607527178687730611213154891285888622112499774673736214051365252825301728611550236108016214070312417296142205601892899633776226073173487156415430656,
  1726477716555032514881224388484652940544171492656434811890402819890782615298602818505088972843417828761635815008053433264845023442320400868356787822657402793190625556719342220025810505962229581890060,
  109540903499627686403658143041954602936229428597483015415059129102151530719108231998926112094667681096249759797333469131605881715683753449265478491686716617506973921081486427029504,
  7584932228227893433466880,
  2025490949752755945120529493179038633395023902564490932620701939128865311207125117061913486671535715560328474692887718609069690572646051890508141942736982568936170583235401940212036717427483555659776,
  0,
  1018263467790144412659189957721736544969172094488818795183613781197792943234704780622382580381268312064,
  0,
  173369442275448174934564338616589290750083600,
  0,
  10002857654433446621085696,
  0,
  190898407842646478002953154769221966626816]

private def factors18 (d : Nat) : List (Nat × Nat) :=
  let word := ((factorTable18[d / 16]?.getD 0) >>> (64*(d%16))) % (2^64)
  [0,1,2,3,4,5].filterMap (fun i =>
    let pair := (word >>> (10*i)) % 1024
    if pair == 0 then none else some (pair % 32, pair / 32))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem factors18_complete : ∀ a b : Fin 18, a.val = 0 ∨ b.val = 0 ∨
    (a.val, b.val) ∈ factors18 (a.val*a.val+b.val*b.val) := by decide +kernel

-- Use row width 36: a cell (r,c) has bit index 36*r+c.
-- Include every fixed rook and every free-row/free-column combination.

private def allBits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x ||| allBits f xs

private lemma allBits_has {α : Type} (f : α → Nat) {xs : List α} {x : α} {k : Nat}
    (hx : x ∈ xs) (hk : (f x).testBit k = true) : (allBits f xs).testBit k = true := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp [allBits, hk]
    · simp [allBits, ih hmem]

private lemma oneBit {k : Nat} : (1 <<< k).testBit k = true := by simp

private def occupancy18 (fixed : List (Nat × Nat)) (fc fv : List Nat) : Nat :=
  let cols := allBits (fun c => 1 <<< c) fv
  allBits (fun t => 1 <<< (36*t.1+t.2)) fixed |||
  allBits (fun r => cols <<< (36*r)) fc

private def maskLegs (mask a b : Nat) : Bool :=
  ((mask >>> (36*a+b)) &&& mask != 0) || ((mask >>> (36*a-b)) &&& mask != 0)

private def notInPossible (n mask d : Nat) : Bool :=
  if n == 18 then (factors18 d).all (fun t => !(maskLegs mask t.1 t.2)) else false

private def lookupFixed : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (c, v) :: rest, k => if c == k then some v else lookupFixed rest k

private lemma lookupFixed_mem {fixed : List (Nat × Nat)} {k v : Nat}
    (h : lookupFixed fixed k = some v) : (k, v) ∈ fixed := by
  induction fixed with
  | nil => simp [lookupFixed] at h
  | cons p rest ih =>
    rcases p with ⟨c, w⟩
    simp only [lookupFixed] at h
    by_cases hck : c == k
    · rw [if_pos hck] at h
      have hc : c = k := beq_iff_eq.mp hck
      have hw : w = v := Option.some.inj h
      subst hc; subst hw
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [if_neg hck] at h
      exact List.mem_cons_of_mem _ (ih h)

private def checkLeaf (n : Nat) (fixed : List (Nat × Nat)) (mask : Nat)
    (x y u1 v1 u2 v2 u3 v3 u4 v4 : Nat) : Bool :=
  if x == y || x + y == n - 1 || !(u1 < v1 && u2 < v2 && u3 < v3 && u4 < v4) then false
  else
    match lookupFixed fixed x, lookupFixed fixed y,
          lookupFixed fixed u1, lookupFixed fixed v1,
          lookupFixed fixed u2, lookupFixed fixed v2,
          lookupFixed fixed u3, lookupFixed fixed v3,
          lookupFixed fixed u4, lookupFixed fixed v4 with
    | some vx, some vy, some wu1, some wv1, some wu2, some wv2, some wu3, some wv3, some wu4, some wv4 =>
      let sw (t w : Nat) : Nat := if t == x then vy else if t == y then vx else w
      let d1 := sqDist u1 v1 (sw u1 wu1) (sw v1 wv1)
      let d2 := sqDist u2 v2 (sw u2 wu2) (sw v2 wv2)
      let d3 := sqDist u3 v3 (sw u3 wu3) (sw v3 wv3)
      let d4 := sqDist u4 v4 (sw u4 wu4) (sw v4 wv4)
      d1 < d2 && d2 < d3 && d3 < d4 &&
        notInPossible n mask d1 &&
        notInPossible n mask d2 &&
        notInPossible n mask d3 &&
        notInPossible n mask d4
    | _, _, _, _, _, _, _, _, _, _ => false

private def checkPacked (n : Nat) (fixed : List (Nat × Nat)) (mask p : Nat) : Bool :=
  checkLeaf n fixed mask (p / 1 % 32) (p / 32 % 32) (p / 1024 % 32) (p / 32768 % 32) (p / 1048576 % 32) (p / 33554432 % 32) (p / 1073741824 % 32) (p / 34359738368 % 32) (p / 1099511627776 % 32) (p / 35184372088832 % 32)

mutual
  private inductive Cert where
    | L (p : Nat)
    | X (p : Nat) (ch : CertList)
    | C (c : Nat) (ch : CertList)
    | V (v : Nat) (ch : CertList)

  private inductive CertList where
    | nil
    | cons (key : Nat) (val : Cert) (tail : CertList)
end

private def CertList.hasKey (k : Nat) : CertList → Bool
  | .nil => false
  | .cons k' _ tail => (k' == k) || tail.hasKey k

private def forbidCell (n key : Nat) : Nat :=
  let r := key / n
  let c := key % n
  (1 <<< (36*r+c)) ||| (1 <<< (36*(n-1-r)+(n-1-c)))

private def forbidden (n : Nat) : CertList → Nat
  | .nil => 0
  | .cons k _ tail => forbidCell n k ||| forbidden n tail

private def removeBits (mask excluded : Nat) : Nat := mask ^^^ (mask &&& excluded)

mutual
  private def checkCert (n v0 : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) : Cert → Bool
    | .L p => checkPacked n fixed (occupancy18 fixed fc fv) p
    | .X p ch =>
      (n == 18) && checkCutList n v0 fixed fc fv ch &&
      checkPacked n fixed (removeBits (occupancy18 fixed fc fv) (forbidden n ch)) p
    | .C c ch =>
      (c < n) &&
      fc.any (fun x => x == c) &&
      fv.all (fun v => (c < v0 && (v == 0 || v == n - 1)) || ch.hasKey v) &&
      checkColList n v0 c fixed fc fv ch
    | .V v ch =>
      (v < n) &&
      fv.any (fun x => x == v) &&
      fc.all (fun c => (v == 0 && (c < v0 || n - 1 - v0 < c)) || ch.hasKey c) &&
      checkValList n v0 v fixed fc fv ch

  private def checkColList (n v0 c : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) :
      CertList → Bool
    | .nil => true
    | .cons v sub tail =>
      let fc' := fc.filter (fun x => x != c && x != n - 1 - c)
      let fv' := fv.filter (fun x => x != v && x != n - 1 - v)
      checkCert n v0 ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed) fc' fv' sub &&
      checkColList n v0 c fixed fc fv tail

  private def checkValList (n v0 v : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) :
      CertList → Bool
    | .nil => true
    | .cons c sub tail =>
      let fc' := fc.filter (fun x => x != c && x != n - 1 - c)
      let fv' := fv.filter (fun x => x != v && x != n - 1 - v)
      checkCert n v0 ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed) fc' fv' sub &&
      checkValList n v0 v fixed fc fv tail

  private def checkCutList (n v0 : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) :
      CertList → Bool
    | .nil => true
    | .cons k sub tail =>
      let r := k / n
      let c := k % n
      let fc' := fc.filter (fun x => x != r && x != n - 1 - r)
      let fv' := fv.filter (fun x => x != c && x != n - 1 - c)
      (r < n) && checkCert n v0 ((r,c)::(n-1-r,n-1-c)::fixed) fc' fv' sub &&
        checkCutList n v0 fixed fc fv tail
end

private def Matches (n : Nat) (σ : Equiv.Perm (Fin n))
    (fixed : List (Nat × Nat)) (fc fv : List Nat) : Prop :=
  (∀ p ∈ fixed, ∃ h : p.1 < n, (σ ⟨p.1, h⟩).val = p.2) ∧
  (∀ i : Fin n, (∃ p ∈ fixed, p.1 = i.val) ∨ i.val ∈ fc) ∧
  (∀ i : Fin n, i.val ∈ fc → (σ i).val ∈ fv) ∧
  (∀ i : Fin n, (σ i).val ∈ fv → i.val ∈ fc)

private def RookMask (n : Nat) (σ : Equiv.Perm (Fin n)) (mask : Nat) : Prop :=
  ∀ i : Fin n, mask.testBit (36*i.val+(σ i).val) = true

private lemma occupancy_has_rook {n : Nat} {σ : Equiv.Perm (Fin n)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat} (hm : Matches n σ fixed fc fv) :
    RookMask n σ (occupancy18 fixed fc fv) := by
  intro i
  simp only [occupancy18, Nat.testBit_or, Bool.or_eq_true]
  rcases hm.2.1 i with ⟨p,hp,hi⟩ | hi
  · left
    have hpv : p.2 = (σ i).val := by
      obtain ⟨h,he⟩ := hm.1 p hp
      rw [←he]
      exact congrArg (fun x => (σ x).val) (Fin.ext hi)
    apply allBits_has _ hp
    rw [show p.1 = i.val from hi,show p.2 = (σ i).val from hpv]
    exact oneBit
  · right
    have hcol := allBits_has (fun c => 1 <<< c) (hm.2.2.1 i hi) oneBit
    apply allBits_has _ hi
    rw [Nat.testBit_shiftLeft]
    simp [hcol]

private lemma bit_intersects {m p q k : Nat} (hp : m.testBit p = true) (hq : m.testBit q = true)
    (h : k+p = q) : (m >>> k) &&& m ≠ 0 := by
  intro hz
  have t := congrArg (fun z : Nat => z.testBit p) hz
  simp [Nat.testBit_and,Nat.testBit_shiftRight,h,hp,hq] at t

private lemma maskLegs_true {σ : Equiv.Perm (Fin 18)}
    {mask : Nat} (hm : RookMask 18 σ mask)
    (i j : Fin 18) (hij : i.val < j.val) :
    maskLegs mask (absDiff i.val j.val)
      (absDiff (σ i).val (σ j).val) = true := by
  have hi := hm i
  have hj := hm j
  have hdx : absDiff i.val j.val = j.val-i.val := by simp [absDiff,le_of_lt hij]
  rw [hdx]
  simp only [maskLegs,Bool.or_eq_true,bne_iff_ne]
  by_cases hy : (σ i).val ≤ (σ j).val
  · left
    apply bit_intersects hi hj
    simp [absDiff,hy]
    omega
  · right
    apply bit_intersects hi hj
    simp [absDiff,hy]
    have hiBound := (σ i).isLt
    have hjBound := (σ j).isLt
    omega

private lemma notInPossible_sound {n : Nat} {σ : Equiv.Perm (Fin n)}
    {mask d : Nat}
    (hm : RookMask n σ mask) (hcheck : notInPossible n mask d = true) :
    (d : ℤ) ∉ colors n σ := by
  intro hmem
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨⟨i,j⟩,hij,hd⟩
  have hsq : sqDist i.val j.val (σ i).val (σ j).val = d := by
    have h1 := sqDist_cast_eq i.val j.val (σ i).val (σ j).val
    exact_mod_cast (h1.trans hd)
  let a := absDiff i.val j.val
  let b := absDiff (σ i).val (σ j).val
  have hai : i.val < j.val := hij
  have hsij : (σ i).val ≠ (σ j).val := fun he => (ne_of_lt hai) (congrArg Fin.val (σ.injective (Fin.ext he)))
  have ha0 : a ≠ 0 := by dsimp [a]; unfold absDiff; split_ifs <;> omega
  have hb0 : b ≠ 0 := by dsimp [b]; unfold absDiff; split_ifs <;> omega
  have hdist : a*a + b*b = d := hsq
  by_cases hn : n = 18
  · subst n
    have a_lt : a < 18 := absDiff_lt i.isLt j.isLt
    have b_lt : b < 18 := absDiff_lt (σ i).isLt (σ j).isLt
    have hmemb : (a,b) ∈ factors18 d := by
      rw [← hdist]
      exact (factors18_complete ⟨a,a_lt⟩ ⟨b,b_lt⟩).resolve_left ha0 |>.resolve_left hb0
    simp only [notInPossible, beq_self_eq_true, if_true] at hcheck
    have h := List.all_eq_true.mp hcheck (a,b) hmemb
    simp [a,b,maskLegs_true hm i j hij] at h
  · simp [notInPossible, hn] at hcheck

private lemma checkLeaf_sound {n : Nat} (heven : Even n) {σ : Equiv.Perm (Fin n)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {x y u1 v1 u2 v2 u3 v3 u4 v4 : Nat}
    (hm : Matches n σ fixed fc fv) {mask : Nat} (hmask : RookMask n σ mask)
    (hcheck : checkLeaf n fixed mask x y u1 v1 u2 v2 u3 v3 u4 v4 = true) :
    HasGoodSwap n σ := by
  unfold checkLeaf at hcheck
  have hbad : ¬ ((x == y || x + y == n - 1 || !(u1 < v1 && u2 < v2 && u3 < v3 && u4 < v4)) = true) := by
    intro h; rw [if_pos h] at hcheck; simp at hcheck
  rw [if_neg hbad] at hcheck
  have hxne : x ≠ y := by intro h; apply hbad; simp [h]
  have hxrev : x + y ≠ n - 1 := by intro h; apply hbad; simp [h]
  have hlt_u1v1 : u1 < v1 := by by_contra h; apply hbad; simp [h]
  have hlt_u2v2 : u2 < v2 := by by_contra h; apply hbad; simp [h]
  have hlt_u3v3 : u3 < v3 := by by_contra h; apply hbad; simp [h]
  have hlt_u4v4 : u4 < v4 := by by_contra h; apply hbad; simp [h]
  cases hx : lookupFixed fixed x with
  | none => rw [hx] at hcheck; simp at hcheck
  | some vx =>
  rw [hx] at hcheck
  cases hy : lookupFixed fixed y with
  | none => rw [hy] at hcheck; simp at hcheck
  | some vy =>
  rw [hy] at hcheck
  cases hu1 : lookupFixed fixed u1 with
  | none => rw [hu1] at hcheck; simp at hcheck
  | some wu1 =>
  rw [hu1] at hcheck
  cases hv1 : lookupFixed fixed v1 with
  | none => rw [hv1] at hcheck; simp at hcheck
  | some wv1 =>
  rw [hv1] at hcheck
  cases hu2 : lookupFixed fixed u2 with
  | none => rw [hu2] at hcheck; simp at hcheck
  | some wu2 =>
  rw [hu2] at hcheck
  cases hv2 : lookupFixed fixed v2 with
  | none => rw [hv2] at hcheck; simp at hcheck
  | some wv2 =>
  rw [hv2] at hcheck
  cases hu3 : lookupFixed fixed u3 with
  | none => rw [hu3] at hcheck; simp at hcheck
  | some wu3 =>
  rw [hu3] at hcheck
  cases hv3 : lookupFixed fixed v3 with
  | none => rw [hv3] at hcheck; simp at hcheck
  | some wv3 =>
  rw [hv3] at hcheck
  cases hu4 : lookupFixed fixed u4 with
  | none => rw [hu4] at hcheck; simp at hcheck
  | some wu4 =>
  rw [hu4] at hcheck
  cases hv4 : lookupFixed fixed v4 with
  | none => rw [hv4] at hcheck; simp at hcheck
  | some wv4 =>
  rw [hv4] at hcheck
  dsimp only at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨h12, h23⟩, h34⟩, hn1⟩, hn2⟩, hn3⟩, hn4⟩ := hcheck
  obtain ⟨hx_lt, hσx⟩ := hm.1 (x, vx) (lookupFixed_mem hx)
  obtain ⟨hy_lt, hσy⟩ := hm.1 (y, vy) (lookupFixed_mem hy)
  obtain ⟨hu1_lt, hσu1⟩ := hm.1 (u1, wu1) (lookupFixed_mem hu1)
  obtain ⟨hv1_lt, hσv1⟩ := hm.1 (v1, wv1) (lookupFixed_mem hv1)
  obtain ⟨hu2_lt, hσu2⟩ := hm.1 (u2, wu2) (lookupFixed_mem hu2)
  obtain ⟨hv2_lt, hσv2⟩ := hm.1 (v2, wv2) (lookupFixed_mem hv2)
  obtain ⟨hu3_lt, hσu3⟩ := hm.1 (u3, wu3) (lookupFixed_mem hu3)
  obtain ⟨hv3_lt, hσv3⟩ := hm.1 (v3, wv3) (lookupFixed_mem hv3)
  obtain ⟨hu4_lt, hσu4⟩ := hm.1 (u4, wu4) (lookupFixed_mem hu4)
  obtain ⟨hv4_lt, hσv4⟩ := hm.1 (v4, wv4) (lookupFixed_mem hv4)
  let xf : Fin n := ⟨x, hx_lt⟩
  let yf : Fin n := ⟨y, hy_lt⟩
  refine ⟨xf, yf, fun heq => hxne (congrArg Fin.val heq), ?_, ?_⟩
  · intro i hi hri
    obtain ⟨m, rfl⟩ := heven
    rcases hi with rfl | rfl <;> rcases hri with h2 | h2 <;>
      (have hv := congrArg Fin.val h2; simp only [Fin.val_rev, xf, yf] at hv; omega)
  · let sw (t w : Nat) : Nat := if t == x then vy else if t == y then vx else w
    have hsw_eq : ∀ (t : Fin n) (w : Nat), (σ t).val = w →
        ((σ * Equiv.swap xf yf) t).val = sw t.val w := by
      intro t w htw
      simp only [Equiv.Perm.mul_apply, sw]
      by_cases htx : t.val = x
      · have ht : t = xf := Fin.ext htx
        rw [if_pos (beq_iff_eq.mpr htx), ht, Equiv.swap_apply_left]
        exact hσy
      · rw [if_neg (by simp [htx])]
        by_cases hty : t.val = y
        · have ht : t = yf := Fin.ext hty
          rw [if_pos (beq_iff_eq.mpr hty), ht, Equiv.swap_apply_right]
          exact hσx
        · rw [if_neg (by simp [hty]),
            Equiv.swap_apply_of_ne_of_ne (fun e => htx (congrArg Fin.val e))
              (fun e => hty (congrArg Fin.val e))]
          exact htw
    have hmem_col : ∀ (u v wu wv : Nat) (hu_lt : u < n) (hv_lt : v < n),
        u < v → (σ ⟨u, hu_lt⟩).val = wu → (σ ⟨v, hv_lt⟩).val = wv →
        (sqDist u v (sw u wu) (sw v wv) : ℤ) ∈ colors n (σ * Equiv.swap xf yf) := by
      intro u v wu wv hu_lt hv_lt huv hsu hsv
      simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(⟨u, hu_lt⟩, ⟨v, hv_lt⟩), huv, ?_⟩
      rw [hsw_eq ⟨u, hu_lt⟩ wu hsu, hsw_eq ⟨v, hv_lt⟩ wv hsv]
      exact (sqDist_cast_eq u v (sw u wu) (sw v wv)).symm
    let d1 : ℤ := (sqDist u1 v1 (sw u1 wu1) (sw v1 wv1) : ℤ)
    let d2 : ℤ := (sqDist u2 v2 (sw u2 wu2) (sw v2 wv2) : ℤ)
    let d3 : ℤ := (sqDist u3 v3 (sw u3 wu3) (sw v3 wv3) : ℤ)
    let d4 : ℤ := (sqDist u4 v4 (sw u4 wu4) (sw v4 wv4) : ℤ)
    have hsub : ({d1, d2, d3, d4} : Finset ℤ) ⊆ colors n (σ * Equiv.swap xf yf) \ colors n σ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_sdiff]
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨hmem_col u1 v1 wu1 wv1 hu1_lt hv1_lt hlt_u1v1 hσu1 hσv1, notInPossible_sound hmask hn1⟩
      · exact ⟨hmem_col u2 v2 wu2 wv2 hu2_lt hv2_lt hlt_u2v2 hσu2 hσv2, notInPossible_sound hmask hn2⟩
      · exact ⟨hmem_col u3 v3 wu3 wv3 hu3_lt hv3_lt hlt_u3v3 hσu3 hσv3, notInPossible_sound hmask hn3⟩
      · exact ⟨hmem_col u4 v4 wu4 wv4 hu4_lt hv4_lt hlt_u4v4 hσu4 hσv4, notInPossible_sound hmask hn4⟩
    have hcard_le := Finset.card_le_card hsub
    have hne12 : d1 ≠ d2 := by dsimp [d1, d2, sw]; omega
    have hne13 : d1 ≠ d3 := by dsimp [d1, d3, sw]; omega
    have hne14 : d1 ≠ d4 := by dsimp [d1, d4, sw]; omega
    have hne23 : d2 ≠ d3 := by dsimp [d2, d3, sw]; omega
    have hne24 : d2 ≠ d4 := by dsimp [d2, d4, sw]; omega
    have hne34 : d3 ≠ d4 := by dsimp [d3, d4, sw]; omega
    have hcard4 : ({d1, d2, d3, d4} : Finset ℤ).card = 4 := by
      simp [hne12, hne13, hne14, hne23, hne24, hne34]
    omega

private lemma checkPacked_sound {n : Nat} (heven : Even n) {σ : Equiv.Perm (Fin n)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat} {mask p : Nat}
    (hm : Matches n σ fixed fc fv) (hmask : RookMask n σ mask)
    (hcheck : checkPacked n fixed mask p = true) : HasGoodSwap n σ := by
  unfold checkPacked at hcheck
  exact checkLeaf_sound heven hm hmask hcheck

private lemma removeBits_safe {n : Nat} {σ : Equiv.Perm (Fin n)} {mask excluded : Nat}
    (hm : RookMask n σ mask)
    (hx : ∀ i : Fin n, excluded.testBit (36*i.val+(σ i).val) = false) :
    RookMask n σ (removeBits mask excluded) := by
  intro i
  simp [removeBits, Nat.testBit_xor, Nat.testBit_and, hm i, hx i]

private lemma unused_bit {σ : Equiv.Perm (Fin 18)} {r c : Nat}
    (hr : r < 18) (hc : c < 18) (hne : (σ ⟨r, hr⟩).val ≠ c) (i : Fin 18) :
    (1 <<< (36*r+c)).testBit (36*i.val+(σ i).val) = false := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  apply decide_eq_false
  intro h
  have hi := i.isLt
  have hv := (σ i).isLt
  have hrowVal : i.val = r := by omega
  have hrow : i = ⟨r,hr⟩ := Fin.ext hrowVal
  have hcol : (σ i).val = c := by omega
  exact hne (hrow ▸ hcol)

private lemma forbidCell_safe {n : Nat} {σ : Equiv.Perm (Fin n)}
    (hn : n = 18) (hsym : CentralSym n σ) (k : Nat)
    (hr : k / n < n) (hne : (σ ⟨k/n,hr⟩).val ≠ k % n) :
    ∀ i : Fin n, (forbidCell n k).testBit (36*i.val+(σ i).val) = false := by
  subst n
  intro i
  let r := k / 18
  let c := k % 18
  have hc : c < 18 := Nat.mod_lt _ (by decide)
  have hr2 : 17-r < 18 := by omega
  have hc2 : 17-c < 18 := by omega
  have hrev : (⟨r, hr⟩ : Fin 18).rev = ⟨17-r,hr2⟩ := by ext; simp [Fin.val_rev]
  have hs := hsym ⟨r,hr⟩
  rw [hrev] at hs
  have hv := (σ ⟨r,hr⟩).isLt
  have hn2 : (σ ⟨17-r,hr2⟩).val ≠ 17-c := by
    change (σ ⟨17-r,hr2⟩).val = 18-1-(σ ⟨r,hr⟩).val at hs
    change (σ ⟨r,hr⟩).val ≠ c at hne
    omega
  change ((1 <<< (36*r+c)) ||| (1 <<< (36*(17-r)+(17-c)))).testBit _ = false
  rw [Nat.testBit_or, unused_bit (r := r) (c := c) hr hc hne i,
      unused_bit hr2 hc2 hn2 i] <;> rfl

private lemma matches_step {n : Nat} {σ : Equiv.Perm (Fin n)}
    (hsym : CentralSym n σ) {fixed : List (Nat × Nat)} {fc fv : List Nat}
    (hm : Matches n σ fixed fc fv) {c v : Nat} (hc : c < n) (hσc : (σ ⟨c, hc⟩).val = v) :
    Matches n σ ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed)
      (fc.filter (fun x => x != c && x != n - 1 - c))
      (fv.filter (fun x => x != v && x != n - 1 - v)) := by
  have hc2 : n - 1 - c < n := by omega
  have hσc2 : (σ ⟨n - 1 - c, hc2⟩).val = n - 1 - v := by
    have hrev : (⟨c, hc⟩ : Fin n).rev = ⟨n - 1 - c, hc2⟩ := by ext; simp [Fin.val_rev]; omega
    rw [← hrev, hsym ⟨c, hc⟩, hσc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hc, hσc⟩
    · rcases List.mem_cons.mp hp' with rfl | hpf
      · exact ⟨hc2, hσc2⟩
      · exact hm.1 p hpf
  · intro i
    by_cases h1 : i.val = c
    · exact Or.inl ⟨(c, v), List.mem_cons.mpr (Or.inl rfl), h1.symm⟩
    · by_cases h2 : i.val = n - 1 - c
      · exact Or.inl ⟨(n - 1 - c, n - 1 - v), List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), h2.symm⟩
      · rcases hm.2.1 i with ⟨p, hpf, hpi⟩ | hifc
        · exact Or.inl ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpf), hpi⟩
        · exact Or.inr (List.mem_filter.mpr ⟨hifc, by simp [h1, h2]⟩)
  · intro i hi
    rw [List.mem_filter] at hi ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi ⊢
    refine ⟨hm.2.2.1 i hi.1, ?_, ?_⟩
    · intro heq
      have : i = ⟨c, hc⟩ := σ.injective (Fin.ext (heq.trans hσc.symm))
      exact hi.2.1 (congrArg Fin.val this)
    · intro heq
      have : i = ⟨n - 1 - c, hc2⟩ := σ.injective (Fin.ext (heq.trans hσc2.symm))
      exact hi.2.2 (congrArg Fin.val this)
  · intro i hi
    rw [List.mem_filter] at hi ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi ⊢
    refine ⟨hm.2.2.2 i hi.1, ?_, ?_⟩
    · intro heq
      have : i = ⟨c, hc⟩ := Fin.ext heq
      exact hi.2.1 (by rw [this, hσc])
    · intro heq
      have : i = ⟨n - 1 - c, hc2⟩ := Fin.ext heq
      exact hi.2.2 (by rw [this, hσc2])

mutual
  private lemma checkCert_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (fixed : List (Nat × Nat)) (fc fv : List Nat) (cert : Cert)
      (hm : Matches n σ fixed fc fv)
      (hcheck : checkCert n v0 fixed fc fv cert = true) :
      HasGoodSwap n σ := by
    cases cert with
    | L p =>
      exact checkPacked_sound heven hm (occupancy_has_rook hm) hcheck
    | X p ch =>
      simp only [checkCert, Bool.and_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨hne, hch⟩, hp⟩ := hcheck
      rcases checkCutList_sound n v0 heven σ hsym hn hd4 hne fixed fc fv ch hm hch with h | h
      · exact h
      · exact checkPacked_sound heven hm (removeBits_safe (occupancy_has_rook hm) h) hp
    | C c ch =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨hc, ⟨x, hmem_fc, hxc⟩⟩, hall⟩, hch⟩ := hcheck
      rw [hxc] at hmem_fc
      let v := (σ ⟨c, hc⟩).val
      have hv_mem : v ∈ fv := hm.2.2.1 ⟨c, hc⟩ hmem_fc
      have hnot_d4 : ¬ (c < v0 ∧ (v = 0 ∨ v = n - 1)) := by
        rintro ⟨hcv0, hv0 | hvn⟩
        · have heq : σ⁻¹ ⟨0, by omega⟩ = ⟨c, hc⟩ := by
            apply σ.injective
            change σ (σ.symm ⟨0, by omega⟩) = σ ⟨c, hc⟩
            rw [Equiv.apply_symm_apply]
            exact Fin.ext hv0.symm
          have : (σ⁻¹ ⟨0, by omega⟩).val = c := congrArg Fin.val heq
          omega
        · have hrev0 : (σ (⟨c, hc⟩ : Fin n).rev).val = 0 := by
            have h1 := hsym ⟨c, hc⟩
            change (σ (⟨c, hc⟩ : Fin n).rev).val = n - 1 - v at h1
            omega
          have heq : σ⁻¹ ⟨0, by omega⟩ = (⟨c, hc⟩ : Fin n).rev := by
            apply σ.injective
            change σ (σ.symm ⟨0, by omega⟩) = σ (⟨c, hc⟩ : Fin n).rev
            rw [Equiv.apply_symm_apply]
            exact Fin.ext hrev0.symm
          have : (σ⁻¹ ⟨0, by omega⟩).val = n - 1 - c := by
            simp only [heq, Fin.val_rev, Fin.val_mk]; omega
          omega
      have hkey : ch.hasKey v = true := (hall v hv_mem).resolve_left hnot_d4
      exact checkColList_sound n v0 heven σ hsym hn hd4 c fixed fc fv ch hm hch hkey rfl
    | V v ch =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨hv, ⟨y, hmem_fv, hyv⟩⟩, hall⟩, hch⟩ := hcheck
      rw [hyv] at hmem_fv
      let cf := σ⁻¹ ⟨v, hv⟩
      have hσcf : (σ cf).val = v := by simp [cf]
      have hcfc : cf.val ∈ fc := hm.2.2.2 cf (by rw [hσcf]; exact hmem_fv)
      have hnot_d4 : ¬ (v = 0 ∧ (cf.val < v0 ∨ n - 1 - v0 < cf.val)) := by
        rintro ⟨hv0, hbad⟩
        have hcf0 : cf = σ⁻¹ ⟨0, by omega⟩ := by
          dsimp [cf]; congr 1; exact Fin.ext hv0
        rw [hcf0] at hbad
        omega
      have hkey : ch.hasKey cf.val = true := (hall cf.val hcfc).resolve_left hnot_d4
      exact checkValList_sound n v0 heven σ hsym hn hd4 v fixed fc fv ch hm hch cf.isLt hkey hσcf

  private lemma checkColList_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (c : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) (ch : CertList)
      (hm : Matches n σ fixed fc fv)
      (hch : checkColList n v0 c fixed fc fv ch = true)
      {hc : c < n} {v : Nat} (hkey : ch.hasKey v = true) (hσc : (σ ⟨c, hc⟩).val = v) :
      HasGoodSwap n σ := by
    cases ch with
    | nil => simp [CertList.hasKey] at hkey
    | cons v' sub tail =>
      simp only [checkColList, Bool.and_eq_true] at hch
      simp only [CertList.hasKey, Bool.or_eq_true, beq_iff_eq] at hkey
      rcases hkey with rfl | htail
      · exact checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ sub
          (matches_step hsym hm hc hσc) hch.1
      · exact checkColList_sound n v0 heven σ hsym hn hd4 c fixed fc fv tail
          hm hch.2 htail hσc

  private lemma checkValList_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (v : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) (ch : CertList)
      (hm : Matches n σ fixed fc fv)
      (hch : checkValList n v0 v fixed fc fv ch = true)
      {c : Nat} (hc : c < n) (hkey : ch.hasKey c = true) (hσc : (σ ⟨c, hc⟩).val = v) :
      HasGoodSwap n σ := by
    cases ch with
    | nil => simp [CertList.hasKey] at hkey
    | cons c' sub tail =>
      simp only [checkValList, Bool.and_eq_true] at hch
      simp only [CertList.hasKey, Bool.or_eq_true, beq_iff_eq] at hkey
      rcases hkey with rfl | htail
      · exact checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ sub
          (matches_step hsym hm hc hσc) hch.1
      · exact checkValList_sound n v0 heven σ hsym hn hd4 v fixed fc fv tail
          hm hch.2 hc htail hσc

  private lemma checkCutList_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (hne : n = 18) (fixed : List (Nat × Nat)) (fc fv : List Nat) (ch : CertList)
      (hm : Matches n σ fixed fc fv)
      (hch : checkCutList n v0 fixed fc fv ch = true) :
      HasGoodSwap n σ ∨ (∀ i : Fin n, (forbidden n ch).testBit (36*i.val+(σ i).val) = false) := by
    cases ch with
    | nil => right; simp [forbidden]
    | cons k sub tail =>
      simp only [checkCutList, Bool.and_eq_true, decide_eq_true_eq] at hch
      obtain ⟨⟨hr, hsub⟩, htail⟩ := hch
      by_cases hσ : (σ ⟨k/n,hr⟩).val = k % n
      · left
        exact checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ sub
          (matches_step hsym hm hr hσ) hsub
      · rcases checkCutList_sound n v0 heven σ hsym hn hd4 hne fixed fc fv tail hm htail with h | h
        · exact Or.inl h
        · right
          intro i
          simp [forbidden, Nat.testBit_or, forbidCell_safe hne hsym k hr hσ i, h i]
end

private lemma matches_init {n v0 : Nat} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hsym : CentralSym n σ) (h0 : (σ ⟨0, by omega⟩).val = v0) :
    Matches n σ [(0, v0), (n - 1, n - 1 - v0)]
      ((List.range n).filter (fun x => x != 0 && x != n - 1))
      ((List.range n).filter (fun x => x != v0 && x != n - 1 - v0)) := by
  have hm0 : Matches n σ [] (List.range n) (List.range n) := by
    refine ⟨fun _ h => by simp at h, fun i => Or.inr (List.mem_range.mpr i.isLt),
      fun i _ => List.mem_range.mpr (σ i).isLt, fun i _ => List.mem_range.mpr i.isLt⟩
  simpa using matches_step hsym hm0 (c := 0) (v := v0) (by omega) h0

private lemma solve_v0 (n v0 : Nat) (heven : Even n) (hn : 2 ≤ n) (cert : Cert)
    (hcert : checkCert n v0 [(0, v0), (n - 1, n - 1 - v0)]
      ((List.range n).filter (fun x => x != 0 && x != n - 1))
      ((List.range n).filter (fun x => x != v0 && x != n - 1 - v0)) cert = true)
    (σ : Equiv.Perm (Fin n)) (hsym : CentralSym n σ)
    (h0 : (σ ⟨0, by omega⟩).val = v0)
    (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0) :
    HasGoodSwap n σ :=
  checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ cert (matches_init hn hsym h0) hcert

/-! ### Part 3: Compressed certificates for n = 18 -/

-- A postorder word carries a two-bit tag and a nine-bit child key. The
-- remainder stores ten five-bit leaf coordinates and/or a child count.
private def takeCerts : Nat → List (Nat × Cert) → CertList × List (Nat × Cert)
  | 0, stk => (.nil, stk)
  | _+1, [] => (.nil, [])
  | n+1, (k,c)::stk =>
    let (ch, rest) := takeCerts n stk
    (.cons k c ch, rest)

private def decodeWord (stk : List (Nat × Cert)) (w : Nat) : List (Nat × Cert) :=
  let tag := w % 4
  let key := w / 4 % 512
  let data := w / 2048
  if tag == 0 then (key, .L data)::stk
  else
    let (ch, rest) := takeCerts (data % 512) stk
    let p := data / 512
    (key, if tag == 1 then .C p ch else if tag == 2 then .V p ch else .X p ch)::rest

private def decode (words : List Nat) : Cert :=
  ((words.foldl decodeWord []).head?).map Prod.snd |>.getD (.L 0)

private lemma checkedC {n v0 c : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat} {ch : CertList}
    (cover : ((c < n) && fc.any (fun x => x == c) &&
      fv.all (fun v => (c < v0 && (v == 0 || v == n - 1)) || ch.hasKey v)) = true)
    (checked : checkColList n v0 c fixed fc fv ch = true) :
    checkCert n v0 fixed fc fv (.C c ch) = true := by
  simp only [checkCert, Bool.and_eq_true] at cover ⊢
  exact ⟨cover, checked⟩

private lemma checkedV {n v0 v : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat} {ch : CertList}
    (cover : ((v < n) && fv.any (fun x => x == v) &&
      fc.all (fun c => (v == 0 && (c < v0 || n - 1 - v0 < c)) || ch.hasKey c)) = true)
    (checked : checkValList n v0 v fixed fc fv ch = true) :
    checkCert n v0 fixed fc fv (.V v ch) = true := by
  simp only [checkCert, Bool.and_eq_true] at cover ⊢
  exact ⟨cover, checked⟩

private lemma checkedCCons {n v0 c v : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {sub : Cert} {tail : CertList}
    (head : checkCert n v0 ((c,v)::(n-1-c,n-1-v)::fixed)
      (fc.filter (fun x => x != c && x != n-1-c))
      (fv.filter (fun x => x != v && x != n-1-v)) sub = true)
    (rest : checkColList n v0 c fixed fc fv tail = true) :
    checkColList n v0 c fixed fc fv (.cons v sub tail) = true := by
  simp only [checkColList, Bool.and_eq_true]
  exact ⟨head,rest⟩

private lemma checkedVCons {n v0 c v : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {sub : Cert} {tail : CertList}
    (head : checkCert n v0 ((c,v)::(n-1-c,n-1-v)::fixed)
      (fc.filter (fun x => x != c && x != n-1-c))
      (fv.filter (fun x => x != v && x != n-1-v)) sub = true)
    (rest : checkValList n v0 v fixed fc fv tail = true) :
    checkValList n v0 v fixed fc fv (.cons c sub tail) = true := by
  simp only [checkValList, Bool.and_eq_true]
  exact ⟨head,rest⟩

private lemma checkedX {n v0 p : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat} {ch : CertList}
    (hn : (n == 18) = true)
    (checked : checkCutList n v0 fixed fc fv ch = true)
    (leaf : checkPacked n fixed (removeBits (occupancy18 fixed fc fv) (forbidden n ch)) p = true) :
    checkCert n v0 fixed fc fv (.X p ch) = true := by
  simp only [checkCert, Bool.and_eq_true]
  exact ⟨⟨hn, checked⟩, leaf⟩

private lemma checkedXCons {n v0 k : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {sub : Cert} {tail : CertList}
    (hr : k / n < n)
    (head : checkCert n v0 ((k/n,k%n)::(n-1-k/n,n-1-k%n)::fixed)
      (fc.filter (fun x => x != k/n && x != n-1-k/n))
      (fv.filter (fun x => x != k%n && x != n-1-k%n)) sub = true)
    (rest : checkCutList n v0 fixed fc fv tail = true) :
    checkCutList n v0 fixed fc fv (.cons k sub tail) = true := by
  simp only [checkCutList, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hr,head⟩,rest⟩

private def c0_0_1 : Cert :=
  decode [1230614028158631996, 1228360028317089848, 1226106200101158964, 1230614165530476592, 1226106200101158956, 1226106200101158952, 1230614165463367716, 1230614165530476576,
  1230614165530476572, 1230614165530476568, 1230614165530476564, 1230680071803633680, 1230680071803633676, 1228360031269880080, 645076999709273360395, 2125825]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_1 : checkCert 18 0 [(1, 1), (16, 16), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c0_0_1 = true := rfl

private def c0_0_17 : Cert :=
  decode [1228428269643170084, 628955274159308408835]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_17 : checkCert 18 0 [(1, 2), (16, 15), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c0_0_17 = true := rfl

private def c0_0_19 : Cert :=
  decode [1226106180418798004, 1228427926110798260, 1226180797212524692, 628955272991077306595, 628955274159308410883]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_19 : checkCert 18 0 [(1, 3), (16, 14), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c0_0_19 = true := rfl

private def c0_0_24 : Cert :=
  decode [1226106184583873092, 1228427926245015988, 1228428063683969232, 1228428200923693204, 627806855051838757163, 1228428266757488848, 1228428201122922644, 628955274159308414979]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_24 : checkCert 18 0 [(1, 4), (16, 13), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c0_0_24 = true := rfl

private def c0_0_32 : Cert :=
  decode [1226187462729335152, 628955273851144505915, 1228427857525539324, 1009658533673435416, 1228428132403445980, 1228427994027065552, 1228289797682954388, 627807980917419420019,
  1009658533673435504, 628955274159308409115, 1228428132403445980, 628955274159308414979]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_32 : checkCert 18 0 [(1, 5), (16, 12), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] c0_0_32 = true := rfl

private def c0_0_44 : Cert :=
  decode [1228428266757488700, 1230468965638209736, 627766372889465456699, 1226105901663715380, 1226106193369104432, 1228428269842399276, 1228427651367108648, 1228427720086585380,
  1228427788806062112, 1228427857525538844, 1228427926247112728, 1226187462739820564, 1228428063683969040, 1228219429205114892, 1228289797949292552, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_44 : checkCert 18 0 [(1, 6), (16, 11), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] c0_0_44 = true := rfl

private def c0_0_60 : Cert :=
  decode [1226040128538869820, 1225971958815785016, 1226044627418546372, 627766371824280012855, 1226106193369104432, 1226191860453016064, 628955273816784767023, 1228428269240516648,
  1226196258638069796, 1226193647297888768, 628955273919863982115, 1228427857527635996, 1226189661698129944, 1226187462739820564, 1226185263571796480, 628812318957073598483,
  1226182933954625548, 1226180797145415688, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_60 : checkCert 18 0 [(1, 7), (16, 10), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] c0_0_60 = true := rfl

private def c0_0_79 : Cert :=
  decode [1226040128538869820, 1225971958815785016, 1226044627418546372, 627766371824280012855, 1228427513928155184, 1228427582647631916, 1228427651367108648, 1228428269842399268,
  1228427788808159264, 1228427788806062664, 628955274159308408863, 1228427926245015576, 1228078691716759572, 1228149060460937232, 1228219429205114892, 1228289797949292552, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_79 : checkCert 18 0 [(1, 8), (16, 9), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] c0_0_79 = true := rfl

private def c0_0_96 : Cert :=
  decode [1226040228432511036, 1225971958815785016, 1226196258629681788, 628955274159308408887, 1228427513928155184, 1228427582647631916, 1228427651367108648, 1228428269842399268,
  1228428269842399264, 1228427857525538844, 1228008322972581912, 1228078691716759572, 1228149060460937232, 1228219429205114892, 1228289797949292552, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_96 : checkCert 18 0 [(1, 9), (16, 8), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] c0_0_96 = true := rfl

private def c0_0_112 : Cert :=
  decode [1226040229372035132, 1225972057503563832, 1226044462160871620, 627662739554827241527, 1228286775502372924, 1232580023668637752, 1235113366381658164, 1239616966078365740,
  1237364685295386664, 1226195788339150884, 1246372365720944672, 1226202443844157468, 1250875965482663960, 1226185057086210064, 1225965456138698764, 1237083623161921544, 2121778,
  1226191860453016064, 1226049025465057468, 627814566786112688175, 1228148375346544844, 1228289524616986776, 628811968212864340275, 1227726710559015116, 1228289112904106136,
  628954957501033355307, 1226196258638069796, 1226194059614748704, 1226191448727552028, 1226189661698129944, 1228078556358181028, 627807840317370009623, 1226185066405953552,
  1226182933954625548, 1226180797145415688, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_112 : checkCert 18 0 [(1, 10), (16, 7), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] c0_0_112 = true := rfl

private def c0_0_148 : Cert :=
  decode [1226040229372035132, 1225972057503563832, 1225903885635092532, 1226202591773065728, 1237364753947754988, 1230680066841772524, 628524054460627945647, 628954887132289177651,
  1226191860453016064, 1228357901031112876, 628955273060870524975, 1239616966147572204, 1228289729162707116, 628955273060870524971, 1226196258638069796, 1226194059614748704,
  1239616966348898796, 628704197381644617759, 1228008254255202328, 1226187198857281556, 1226185066405953552, 1226182933954625548, 1226180797145415688, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_148 : checkCert 18 0 [(1, 11), (16, 6), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] c0_0_148 = true := rfl

private def c0_0_172 : Cert :=
  decode [1228428266757488700, 1225972057503563832, 1230609492673167556, 627662789032850491447, 1228428266958815280, 1228428267627806896, 628955063053075876355, 1226049025465057468,
  1228428267627806892, 627814736110903367727, 1228427650429681724, 1226037875828523064, 1226051224488312884, 1226051224488312876, 1226121496528683048, 1230680067441557540,
  1226051224488312864, 1228428200521039900, 1228427651299999768, 1228427651299999760, 1228289797347409932, 1228289797347409928, 2121769, 1226196258638069796, 1227867585484226592,
  1227937954228404252, 1228008322972581912, 1228078691716759572, 1228149060460937232, 1228219429205114892, 1228289797949292552, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_172 : checkCert 18 0 [(1, 12), (16, 5), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] c0_0_172 = true := rfl

private def c0_0_204 : Cert :=
  decode [1235113092300669276, 628919279448223648387, 1235113366650093916, 628668203768997743175, 1235113092300669276, 628918928704014387771, 1235113366717202780,
  628919279448223648255, 1228357967001223664, 1228008254320214452, 1228008254320214452, 1228287529269133520, 1228289728426606740, 632377903257942497631, 628919279448223660035]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_204 : checkCert 18 0 [(1, 13), (16, 4), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c0_0_204 = true := rfl

private def c0_0_219 : Cert :=
  decode [1228357967068332600, 1228357488848470524, 1228357967001223664, 1228008116881260820, 628740261363035670967, 1228357966934114728, 1228357761578893588, 628919279448223648111,
  1228357966732787920, 627695441642010970391, 628919279448223660035]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_219 : checkCert 18 0 [(1, 14), (16, 3), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c0_0_219 = true := rfl

private def c0_0_230 : Cert :=
  decode [1228357967672312448, 1228357420128993860, 1228357966934114728, 1228357626287423852, 1228357967672312160, 1228149060463034660, 628919279448223657987]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_230 : checkCert 18 0 [(1, 15), (16, 2), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c0_0_230 = true := rfl

private def c0_0_237 : Cert :=
  decode [1228357830233358396, 1228357900160794680, 1230609767488159796, 1230609767488159792, 1084313180551708716, 1084313180551708712, 1230680067441557540, 1230679998793383968,
  1230680067512860700, 1230680067512860696, 1230680067512860692, 1084242779693842448, 1228357832311635980, 1228357832380841992, 2125825]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_237 : checkCert 18 0 [(1, 16), (16, 1), (0, 0), (17, 17)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c0_0_237 = true := rfl

private def c0_0 : Cert :=
  .C 1 (.cons 1 c0_0_1 (.cons 2 c0_0_17 (.cons 3 c0_0_19 (.cons 4 c0_0_24 (.cons 5 c0_0_32 (.cons 6 c0_0_44 (.cons 7 c0_0_60 (.cons 8 c0_0_79 (.cons 9 c0_0_96 (.cons 10 c0_0_112
  (.cons 11 c0_0_148 (.cons 12 c0_0_172 (.cons 13 c0_0_204 (.cons 14 c0_0_219 (.cons 15 c0_0_230 (.cons 16 c0_0_237 .nil))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0 : checkCert 18 0 [(0, 0), (17, 17)] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] c0_0 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h0_0_1 (checkedCCons h0_0_17 (checkedCCons h0_0_19 (checkedCCons h0_0_24 (checkedCCons h0_0_32 (checkedCCons h0_0_44 (checkedCCons h0_0_60 (checkedCCons h0_0_79
  (checkedCCons h0_0_96 (checkedCCons h0_0_112 (checkedCCons h0_0_148 (checkedCCons h0_0_172 (checkedCCons h0_0_204 (checkedCCons h0_0_219 (checkedCCons h0_0_230 (checkedCCons
  h0_0_237 (by rfl)))))))))))))))))

private def c1_1 : Cert :=
  decode [1226178598119997500, 1226178391959470448, 593216923066819414075, 1158626940236726324, 1158626940236726320, 1158626940236726316, 1226178597379703132, 593216958182472026155,
  1158626871450140708, 1158626940236726304, 1158626940236726300, 1158626940236726296, 1158626940236726292, 1158626940236726288, 1158626942386309132, 1226178598119997448, 2125825]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_1 : checkCert 18 1 [(1, 0), (16, 17), (0, 1), (17, 16)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_1 = true := rfl

private def c1_2 : Cert :=
  decode [1084242575516303588, 628884343565797296191, 1084242779527250268, 555132303153385441339, 1226180801503297588, 1226180801503297584, 1226180801503297580, 1226180801503297576,
  1226180801503297572, 1226180801503297568, 1226180801503297564, 1226180801503297560, 1226180801503297556, 1084313010899582992, 1084172344278188044, 1226180801507491848, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_2 : checkCert 18 1 [(2, 0), (15, 17), (0, 1), (17, 16)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_2 = true := rfl

private def c1_3 : Cert :=
  decode [1230473294971605144, 1228219362633121884, 627694303581608873987]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_3 : checkCert 18 1 [(3, 0), (14, 17), (0, 1), (17, 16)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_3 = true := rfl

private def c1_4 : Cert :=
  decode [1228428063618957404, 627804499897864947871, 1225894794329587844, 1228148925171564700, 627658275949633341543, 1226178668852740176, 627658275850849099779]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_4 : checkCert 18 1 [(4, 0), (13, 17), (0, 1), (17, 16)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_4 = true := rfl

private def c1_5 : Cert :=
  decode [1228357626155303044, 1228078556427386988, 1226178666906583120, 627622172253787003043, 1228357626222411908, 1228078625144766572, 1228428269576061012, 627622248120089321475]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_5 : checkCert 18 1 [(5, 0), (12, 17), (0, 1), (17, 16)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_5 = true := rfl

private def c1_6 : Cert :=
  decode [1228357557435826308, 1230679728206250100, 1228428269508952148, 627586143423515596967, 1228357557502935172, 1226108321884275324, 1228008048161784156, 628740261363035672707,
  1230679728206250148, 627586220554685778039, 1228428269508952152, 1228428269508952148, 627586220389329547267]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_6 : checkCert 18 1 [(6, 0), (11, 17), (0, 1), (17, 16)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_6 = true := rfl

private def c1_7 : Cert :=
  decode [1228357488783458364, 1228357488848470072, 1225683817952903336, 627550192857211996215, 1227937954163392680, 627550192857211996211, 1225683970424242220, 1230679659486773416,
  627550192857211996203, 1228218950316261600, 628704198480082503719, 1228427857525538848, 1228428269775290544, 627766367641921391231, 1226106191164932588, 1226105695217385768,
  1230538921998418124, 1228428269777387688, 627777582908793956383, 1228427857525538840, 1228428269441843220, 1228428269441843216, 1228428269842399244, 1226178666906583048, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_7 : checkCert 18 1 [(7, 0), (10, 17), (0, 1), (17, 16)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_7 = true := rfl

private def c1_8 : Cert :=
  decode [1228357420063981628, 1228357420128993336, 1225613517475282996, 1225613517475282992, 1225613517475282988, 1225613603374628904, 1225613517475282980, 1228428269842399264,
  1228427788808159260, 1228427788806062104, 1228428269374734356, 1228428269374734352, 1228428269842399244, 1226178666906583048, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_8 : checkCert 18 1 [(8, 0), (9, 17), (0, 1), (17, 16)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_8 = true := rfl

private def c1_9 : Cert :=
  decode [1228357351344504892, 1228357351409516600, 1228357351409516596, 1225543148731170864, 1225543148731170860, 1225543148731170856, 1225543236778000420, 1228428269842399264,
  1228428269307625500, 1228428269842399256, 1228428269307625492, 1228428269842399248, 1228428269842399244, 1226178666906583048, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9 : checkCert 18 1 [(9, 0), (8, 17), (0, 1), (17, 16)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_9 = true := rfl

private def c1_10 : Cert :=
  decode [1228357282625028156, 1228357967068332088, 1228148991139578152, 628918928704014387255, 1227726781356769456, 1228289112499355816, 590656704434914988619, 1227726366961631472,
  628739910618826410427, 1228286913880850636, 627767456406702135347, 1153626361167675692, 1228427651232891156, 1228428198373556428, 721703024556703924, 1228289797347410072,
  627442063630399449135, 1226194059545543240, 1228428269775290548, 627766005796194748859, 1230539329420525772, 627774205209073424427, 1227726779142177044, 628596112089025611815,
  1228427651367108640, 1228428269240516636, 1228427651367108632, 1228428269240516628, 1228428269842399248, 1228428269842399244, 1226178666906583048, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_10 : checkCert 18 1 [(10, 0), (7, 17), (0, 1), (17, 16)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_10 = true := rfl

private def c1_11 : Cert :=
  decode [1228357213905551420, 1228357967001223224, 1228357967001223220, 1226119295525716532, 1228289044115423384, 628954922316661264435, 1226191860453016064, 1230331938867380408,
  627765970576355625331, 1230538986422927564, 627773079309166581807, 1226119295525716388, 627766153479886735403, 1228427582647632220, 628560083292006647847, 1228427582647631904,
  1230538986422927564, 628955273816784767007, 1228428269173407768, 1228428269173407764, 1228428269842399248, 1228428269842399244, 1226178666906583048, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_11 : checkCert 18 1 [(11, 0), (6, 17), (0, 1), (17, 16)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_11 = true := rfl

private def c1_12 : Cert :=
  decode [1228357145186074684, 1228357966934114360, 1228357966934114356, 1228427992819106232, 1228427992819106088, 1230539055142404300, 627771953409259739187, 1225331778811330604,
  1165377875160859116, 1228286776441897164, 1226034974221402280, 628954887132289177643, 1228359344207233060, 1228427513928155168, 1226105342965579804, 1226105342965579800,
  1228428269106298900, 1228428269842399248, 1228428269842399244, 1226178666906583048, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_12 : checkCert 18 1 [(12, 0), (5, 17), (0, 1), (17, 16)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_12 = true := rfl

private def c1_13 : Cert :=
  decode [1225902963357974588, 1228357692859416632, 1228146792785314304, 628919279448223647799, 1225902964364607536, 1225902964364607532, 1225903307156685384, 937954819103260864,
  627662317802997420075, 1228428269842399816, 937954819103260864, 627662740015462486055, 1225902964173767076, 628955274159308408867, 1226105617296196168, 937954819103260864,
  627765900594426941471, 1226105900764037144, 1226105900764037140, 1228428269842399248, 1228428269842399244, 1226178666906583048, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_13 : checkCert 18 1 [(13, 0), (4, 17), (0, 1), (17, 16)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_13 = true := rfl

private def c1_14 : Cert :=
  decode [1228357761513881660, 1228217161529491512, 1225971065366118452, 1225971065366118448, 1225971065366118444, 1225971957846900776, 1225971957846900772, 1225971957846900768,
  1225971957846900764, 1009722209991917916, 628955274159308408859, 1226105754668106168, 1010010214117867716, 627765865411162148887, 1226105967268986896, 1228428269842399244,
  1226178666906583048, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14 : checkCert 18 1 [(14, 0), (3, 17), (0, 1), (17, 16)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_14 = true := rfl

private def c1_15 : Cert :=
  decode [1228360097036566612, 627732439727282850091, 1228287530273669244, 1226039166367629432, 1226040127500779628, 1226040127500779624, 1228428266757488732, 1228428266757488728,
  1228360097036566612, 627732053230692089859]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_15 : checkCert 18 1 [(15, 0), (2, 17), (0, 1), (17, 16)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_15 = true := rfl

private def c1_16 : Cert :=
  decode [1153698928807051776, 1154120385673887928, 590693851756442423743, 1154120935429701896, 590909848571263060319, 590914527714927970719, 1154120800138232176,
  590909955188457474211, 480193510397889743159, 1154120935429701908, 1010005755971897640, 1154121004149178564, 518274808667367805191, 1226108160823001312, 1154121004082069708,
  1154121004149178568, 1226108229542477980, 1154121006227456152, 590910024493123522563]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_16 : checkCert 18 1 [(16, 0), (1, 17), (0, 1), (17, 16)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] c1_16 = true := rfl

private def c2_2 : Cert :=
  decode [1154121006227456064, 1228289729162707368, 1228289729162707440, 627730294958087735603, 1228289525151760676, 628884341400025438267, 1228289797882184116,
  628884341400025434167, 1228289797951390276, 628884341400025434163, 1228289729162707524, 1228289660512436792, 628884376550037786671, 1228289797882184248, 1228289797882184188,
  1228289797882184176, 1228289797882184116, 865818070898508200, 1225824697174851948, 628884376515678056491, 1228289660512436516, 1228289660512436504, 628884376550037786663,
  1228289660512436504, 628884376550037784611, 1228289797951390048, 1228289797951389988, 628884376515678048287, 1228289797882184248, 628884376550037784603, 1228289797882183700,
  1228289797882183696, 1226178600334589964, 1226035801194823684, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2 : checkCert 18 2 [(2, 0), (15, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_2 = true := rfl

private def c2_3 : Cert :=
  decode [1228219362633121880, 627694159649772144935, 1228287530273669244, 553909083307067312339, 1225965155423289636, 1154120937510076552, 1226178531478798420,
  627694230017409030307, 1156159435558488200, 1228219360286408996, 1081990777783058640, 1153133779205619872, 627694303131711051907, 1226178529465532500, 1228364571054639180,
  627694303581608884227]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3 : checkCert 18 2 [(3, 0), (14, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_3 = true := rfl

private def c2_4 : Cert :=
  decode [1154120868050305224, 590909567096286349379, 1228357694002364544, 1228148993888944224, 556177001516655185983, 1228357694805573760, 1228217161529491580, 1009933117375185000,
  1228428061536485464, 1226178666705256532, 516653410531867109435, 1228149060395925608, 553834809097554233547, 1228357967401779324, 1228428267697012852, 1226185263236251756,
  1226185263236251752, 1226105900830556256, 1228428269842399320, 632274290371949770803, 1226185263303360624, 1226105900897665120, 632274332361663975471, 1228428063482642524,
  1226178666705256532, 369079595251221401779, 1228357694941888640, 1228357967672311932, 1226184645499158648, 1226106175842680932, 1226106176253722720, 1228428269641072732,
  632274331472572201003, 1153555992410914944, 1228428269842399336, 1226105549188497504, 632274330096001620007, 1153485623666737280, 1226106176253722720, 632274328996456435747,
  1228357694539235456, 1228428063482642524, 1226178666705256532, 627550114830440470699, 1228357694941888640, 1228357967672311932, 1228428269641072732, 1228428269842399320,
  627550189459792209951, 1228149060395925672, 627586218256811165811, 1225754332532834400, 632276576464728494107, 1226035455590662300, 1228428269573963864, 627658095669488390167,
  1225894855539097612, 1226178600133263444, 627730188375857039371, 1226106170006110212, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4 : checkCert 18 2 [(4, 0), (13, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_4 = true := rfl

private def c2_5 : Cert :=
  decode [1154121003880743112, 590909602280658438211, 1225824486799245540, 1228078623064391804, 1228078554277806184, 556140938669101946943, 1228360097839775848, 1009159329295368280,
  520400372027364479035, 1228357967672311936, 1228428267697012852, 627622247839842701367, 1225824418002108524, 627622101673515682095, 1225824623902654572, 627622247908562178095,
  1228148993888944232, 627622101707875420463, 1225824623902654568, 627622247942921916459, 1225824486799245540, 1225824074482385024, 1228360097439219816, 633392313519125305383,
  1228428269643169888, 627622101776594897199, 1228428269842399328, 627621961319353159715, 1228428269573963868, 627622101810954635567, 1228428269573963868, 627621996503725248543,
  1228427994765262936, 627622031545289673007, 1228427994964492376, 627622031688097337371, 1226178666636050516, 627622102056841512979, 1226178666772365396, 627694124464292759567,
  1226178600332492884, 627730153191484950539, 1226106170006110212, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5 : checkCert 18 2 [(5, 0), (12, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_5 = true := rfl

private def c2_6_1 : Cert :=
  decode [1226106170006110208]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_1 : checkCert 18 2 [(1, 1), (16, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_1 = true := rfl

private def c2_6_2 : Cert :=
  decode [1228289387712807024, 630038214882155825155]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_2 : checkCert 18 2 [(2, 1), (15, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_2 = true := rfl

private def c2_6_4 : Cert :=
  decode [1228428132269228120, 627694089279920670723]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_4 : checkCert 18 2 [(3, 1), (14, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_4 = true := rfl

private def c2_6_6 : Cert :=
  decode [1228428267493589080, 627658060484009003011]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_6 : checkCert 18 2 [(4, 1), (13, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_6 = true := rfl

private def c2_6_8 : Cert :=
  decode [1225753980337258796, 1226035386527383708, 1228428267426480216, 627586038075450464259]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_8 : checkCert 18 2 [(5, 1), (12, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_8 = true := rfl

private def c2_6_12 : Cert :=
  decode [1228427926245015644, 627586108198341314795, 1225754186294362276, 1228357694941888816, 628919279448223647875, 1225753843099631728, 1228428269842399336, 1226178666906583124,
  635879389096451256323]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_12 : checkCert 18 2 [(7, 1), (10, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_12 = true := rfl

private def c2_6_21 : Cert :=
  decode [1228428269842399328, 627586108163981576427, 1228357557435826336, 627585931967243225219, 1225753774380154992, 1226178666906583124, 634512545443494240259]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_21 : checkCert 18 2 [(8, 1), (9, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_21 = true := rfl

private def c2_6_28 : Cert :=
  decode [1228428269842399332, 627586108129621838059, 1228357557435826336, 627585896782871136387, 1225753705660678256, 1226178666906583124, 634513671343434637315]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_28 : checkCert 18 2 [(9, 1), (8, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_28 = true := rfl

private def c2_6_35 : Cert :=
  decode [1226185263647293544, 627586072910890010931, 1228428198910427228, 553762821872193374411, 1226180801171947752, 627804427400964475039, 1228357486635974960,
  628919279448223647875, 1225754254812774504, 1226178666906583124, 627585862154697322499]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_35 : checkCert 18 2 [(10, 1), (7, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_35 = true := rfl

private def c2_6_46 : Cert :=
  decode [1225754049258061936, 627586072842170534195, 1225754049337753900, 1081708748957483208, 1226180801171947752, 627804427400964475039, 1228357624074928256, 1225754254678294636,
  1226178666906583124, 443340188508401711107]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_46 : checkCert 18 2 [(12, 1), (5, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_46 = true := rfl

private def c2_6_56 : Cert :=
  decode [937804667114160324, 1228008322974679160, 1228428267697012852, 937954887151648880, 1228428269842399336, 937954200627970144, 1228427926245015644, 484448102400640694275]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_56 : checkCert 18 2 [(13, 1), (4, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_56 = true := rfl

private def c2_6_64 : Cert :=
  decode [1228357761513881728, 1010010282166255728, 1160663235774382168, 1226178666906583124, 520364130134435831811]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_64 : checkCert 18 2 [(14, 1), (3, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_64 = true := rfl

private def c2_6_69 : Cert :=
  decode [1081990571087757424, 1228287532354044012, 1228428198975438952, 1228428269775290468, 555926983955168894979]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_69 : checkCert 18 2 [(15, 1), (2, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_69 = true := rfl

private def c2_6_74 : Cert :=
  decode [1154121003475992776, 590909637465030526979]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_74 : checkCert 18 2 [(16, 1), (1, 16), (6, 0), (11, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_6_74 = true := rfl

private def c2_6 : Cert :=
  .V 1 (.cons 1 c2_6_1 (.cons 2 c2_6_2 (.cons 3 c2_6_4 (.cons 4 c2_6_6 (.cons 5 c2_6_8 (.cons 7 c2_6_12 (.cons 8 c2_6_21 (.cons 9 c2_6_28 (.cons 10 c2_6_35 (.cons 12 c2_6_46 (.cons
  13 c2_6_56 (.cons 14 c2_6_64 (.cons 15 c2_6_69 (.cons 16 c2_6_74 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6 : checkCert 18 2 [(6, 0), (11, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_6 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h2_6_1 (checkedVCons h2_6_2 (checkedVCons h2_6_4 (checkedVCons h2_6_6 (checkedVCons h2_6_8 (checkedVCons h2_6_12 (checkedVCons h2_6_21 (checkedVCons h2_6_28
  (checkedVCons h2_6_35 (checkedVCons h2_6_46 (checkedVCons h2_6_56 (checkedVCons h2_6_64 (checkedVCons h2_6_69 (checkedVCons h2_6_74 (by rfl)))))))))))))))

private def c2_7_1 : Cert :=
  decode [1226106170006110208]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_1 : checkCert 18 2 [(1, 1), (16, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_1 = true := rfl

private def c2_7_2 : Cert :=
  decode [1228289797882183772, 1226178600332492884, 627730260769678299139]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_2 : checkCert 18 2 [(2, 1), (15, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_2 = true := rfl

private def c2_7_5 : Cert :=
  decode [1228428132269228124, 627694303440948692995]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_5 : checkCert 18 2 [(3, 1), (14, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_5 = true := rfl

private def c2_7_7 : Cert :=
  decode [1225894992980213852, 627658025299636914179]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_7 : checkCert 18 2 [(4, 1), (13, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_7 = true := rfl

private def c2_7_9 : Cert :=
  decode [1225824211642548524, 1226180796939894940, 1225824211455901788, 627621996503725250563]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_9 : checkCert 18 2 [(5, 1), (12, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_9 = true := rfl

private def c2_7_13 : Cert :=
  decode [1225683542873669936, 1228428269842399320, 553655122313774893259, 1226035317740863648, 1226180797145415836, 1153415254450503808, 1228428267361468508, 1226178666906583124,
  627549974095166715907]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_13 : checkCert 18 2 [(6, 1), (11, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_13 = true := rfl

private def c2_7_22 : Cert :=
  decode [1228427857527636068, 553654805849847105731, 1227937885511024756, 1225683405636042864, 1225683405636042860, 1228428269842399336, 1225683886202617956, 1228427857525538912,
  627549903487011665923]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_22 : checkCert 18 2 [(8, 1), (9, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_22 = true := rfl

private def c2_7_31 : Cert :=
  decode [1228427857525538912, 553654841034219194563, 1227937885511024756, 1225683336916566128, 1227937887589302464, 627549868302639564911, 1225683886135509096, 1225683886135640164,
  1228427857525538912, 627549868302639577091]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_31 : checkCert 18 2 [(9, 1), (8, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_31 = true := rfl

private def c2_7_41 : Cert :=
  decode [1228428269842399320, 406369048451950315715, 1227937885511024756, 1225683886001291376, 793127216279584876, 1225683886001291368, 1225683886001291364, 1228427857525538912,
  627549797933895399427]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_41 : checkCert 18 2 [(11, 1), (6, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_41 = true := rfl

private def c2_7_50 : Cert :=
  decode [1230539054743945416, 627550044465018177843, 1225683680595738924, 1081708817676894408, 1226180797145415836, 1228357624074928256, 1225683885934182504, 1226178666906583124,
  443340223692773799939]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_50 : checkCert 18 2 [(12, 1), (5, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_50 = true := rfl

private def c2_7_59 : Cert :=
  decode [937804735833571528, 1226180797145415836, 1228357692794404992, 1228428269842399336, 1226178666906583124, 480232585940252502019]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_59 : checkCert 18 2 [(13, 1), (4, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_59 = true := rfl

private def c2_7_65 : Cert :=
  decode [1010003279981707440, 1228357761513881728, 1228217161529491580, 1228217161464479864, 1228360097839775848, 1010009664362053732, 1228427857525538912, 1226105686432612444,
  517124947950434271235]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_65 : checkCert 18 2 [(14, 1), (3, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_65 = true := rfl

private def c2_7_74 : Cert :=
  decode [1227937816789450856, 553655122406116690167, 1228287530273669244, 1227937816791548012, 553655122270825224195]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_74 : checkCert 18 2 [(15, 1), (2, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_74 = true := rfl

private def c2_7_79 : Cert :=
  decode [1154121003746525384, 590909672649402615811]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_79 : checkCert 18 2 [(16, 1), (1, 16), (7, 0), (10, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_7_79 = true := rfl

private def c2_7 : Cert :=
  .V 1 (.cons 1 c2_7_1 (.cons 2 c2_7_2 (.cons 3 c2_7_5 (.cons 4 c2_7_7 (.cons 5 c2_7_9 (.cons 6 c2_7_13 (.cons 8 c2_7_22 (.cons 9 c2_7_31 (.cons 11 c2_7_41 (.cons 12 c2_7_50 (.cons
  13 c2_7_59 (.cons 14 c2_7_65 (.cons 15 c2_7_74 (.cons 16 c2_7_79 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7 : checkCert 18 2 [(7, 0), (10, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_7 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h2_7_1 (checkedVCons h2_7_2 (checkedVCons h2_7_5 (checkedVCons h2_7_7 (checkedVCons h2_7_9 (checkedVCons h2_7_13 (checkedVCons h2_7_22 (checkedVCons h2_7_31
  (checkedVCons h2_7_41 (checkedVCons h2_7_50 (checkedVCons h2_7_59 (checkedVCons h2_7_65 (checkedVCons h2_7_74 (checkedVCons h2_7_79 (by rfl)))))))))))))))

private def c2_8_1 : Cert :=
  decode [1226106170006110208]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_1 : checkCert 18 2 [(1, 1), (16, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_1 = true := rfl

private def c2_8_2 : Cert :=
  decode [1228289728762151040, 630038144446906763267]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_2 : checkCert 18 2 [(2, 1), (15, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_2 = true := rfl

private def c2_8_4 : Cert :=
  decode [1228428132269228128, 627694303406588954627]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_4 : checkCert 18 2 [(3, 1), (14, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_4 = true := rfl

private def c2_8_6 : Cert :=
  decode [1225894992711778400, 627658275709115172867]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_6 : checkCert 18 2 [(4, 1), (13, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_6 = true := rfl

private def c2_8_8 : Cert :=
  decode [1225824142923137324, 1226180796939894940, 1225824623691038816, 627621961319353161731]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_8 : checkCert 18 2 [(5, 1), (12, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_8 = true := rfl

private def c2_8_12 : Cert :=
  decode [1226035386326188192, 1225753773927301248, 1225753774380286064, 1226178666906583124, 634438236049642627075]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_12 : checkCert 18 2 [(6, 1), (11, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_12 = true := rfl

private def c2_8_17 : Cert :=
  decode [1227867518912233576, 553690799462460426439, 1225613448806138020, 1225613105158422656, 1225613105611341944, 1225613105611407472, 1228428269842399336, 1228428267294359648,
  1228428269842399320, 627513909840005054467]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_17 : checkCert 18 2 [(7, 1), (10, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_17 = true := rfl

private def c2_8_27 : Cert :=
  decode [1228427788738953308, 553762892240870443211, 1228357967672311932, 1225612899452977272, 1228428267697012852, 1228427788738953416, 627513804287996070003, 1225613517324288108,
  721139990985769064, 1228428269842399320, 627513804287996084227]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_27 : checkCert 18 2 [(10, 1), (7, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_27 = true := rfl

private def c2_8_38 : Cert :=
  decode [1081638517652127940, 1225612830280515712, 1228357967672311928, 1228428267697012852, 1225613517257179248, 1228428269842399336, 1226105617430085728, 302468832217014482947]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_38 : checkCert 18 2 [(11, 1), (6, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_38 = true := rfl

private def c2_8_46 : Cert :=
  decode [1081708886396305608, 1228357967401779324, 1228357967672311928, 1228428267697012852, 865817579259232368, 1225613517190070380, 1225613517190070376, 1228428269842399320,
  627513733919251906563]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_46 : checkCert 18 2 [(12, 1), (5, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_46 = true := rfl

private def c2_8_55 : Cert :=
  decode [1228357420063981696, 1226178666906583124, 479904104642598932671, 1228357692794404992, 937954887285866608, 937312773099552876, 1228428269842399336, 937954338066923616,
  484520091503841783811]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_55 : checkCert 18 2 [(13, 1), (4, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_55 = true := rfl

private def c2_8_64 : Cert :=
  decode [1228357761513881728, 1228217161529491580, 1228217230183956600, 1228428269842399324, 1009370435789848664, 1226178666906583124, 520259523631041753091]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_64 : checkCert 18 2 [(14, 1), (3, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_64 = true := rfl

private def c2_8_71 : Cert :=
  decode [1228357419124457600, 1228287530273669244, 1228287598458372216, 1227867448045273192, 1228427788738953316, 1228427788806062176, 627732299446134779907]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_71 : checkCert 18 2 [(15, 1), (2, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_71 = true := rfl

private def c2_8_78 : Cert :=
  decode [1154121003610210504, 590909707833774704643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_78 : checkCert 18 2 [(16, 1), (1, 16), (8, 0), (9, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_8_78 = true := rfl

private def c2_8 : Cert :=
  .V 1 (.cons 1 c2_8_1 (.cons 2 c2_8_2 (.cons 3 c2_8_4 (.cons 4 c2_8_6 (.cons 5 c2_8_8 (.cons 6 c2_8_12 (.cons 7 c2_8_17 (.cons 10 c2_8_27 (.cons 11 c2_8_38 (.cons 12 c2_8_46 (.cons
  13 c2_8_55 (.cons 14 c2_8_64 (.cons 15 c2_8_71 (.cons 16 c2_8_78 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8 : checkCert 18 2 [(8, 0), (9, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_8 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h2_8_1 (checkedVCons h2_8_2 (checkedVCons h2_8_4 (checkedVCons h2_8_6 (checkedVCons h2_8_8 (checkedVCons h2_8_12 (checkedVCons h2_8_17 (checkedVCons h2_8_27
  (checkedVCons h2_8_38 (checkedVCons h2_8_46 (checkedVCons h2_8_55 (checkedVCons h2_8_64 (checkedVCons h2_8_71 (checkedVCons h2_8_78 (by rfl)))))))))))))))

private def c2_9_1 : Cert :=
  decode [1226106170006110208]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_1 : checkCert 18 2 [(1, 1), (16, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_1 = true := rfl

private def c2_9_2 : Cert :=
  decode [1228289797882183780, 1226178600332492884, 627730260700958822403]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_2 : checkCert 18 2 [(2, 1), (15, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_2 = true := rfl

private def c2_9_5 : Cert :=
  decode [1228219429070897252, 627694303372229216259]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_5 : checkCert 18 2 [(3, 1), (14, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_5 = true := rfl

private def c2_9_7 : Cert :=
  decode [1225895070214127716, 627658275674755434499]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_7 : checkCert 18 2 [(4, 1), (13, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_7 = true := rfl

private def c2_9_9 : Cert :=
  decode [1225824417465565484, 1226180796939894940, 649645414815367268, 627621926134981072899]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_9 : checkCert 18 2 [(5, 1), (12, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_9 = true := rfl

private def c2_9_13 : Cert :=
  decode [1226035386259144864, 1153555991938728064, 649645414882476144, 1226178666906583124, 634402207252657217539]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_13 : checkCert 18 2 [(6, 1), (11, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_13 = true := rfl

private def c2_9_18 : Cert :=
  decode [1228427720021573736, 553726828259445835979, 1228357967672311932, 1225683336916566136, 1228357488783458420, 649644728425906288, 649644728425906284, 1225683336916697192,
  1228428269842399324, 1228428269842399320, 627549868269420693507]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_18 : checkCert 18 2 [(7, 1), (10, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_18 = true := rfl

private def c2_9_29 : Cert :=
  decode [1228428269842399320, 553727179801445271755, 1228357967672311932, 1153555511640588408, 1228428267697012852, 1228427720021573832, 627477775491010660467, 1227797150168055916,
  1228427720086585448, 1228428269842399320, 627477775491010674691]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_29 : checkCert 18 2 [(10, 1), (7, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_29 = true := rfl

private def c2_9_40 : Cert :=
  decode [1228428269842399320, 406153157144746133699, 1153696180409467008, 1228428267697012852, 793267953767809136, 1227797150168055916, 1228427720086585448, 793267953767809124,
  339362320363326289923]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_40 : checkCert 18 2 [(11, 1), (6, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_40 = true := rfl

private def c2_9_49 : Cert :=
  decode [1081708955115716808, 1228357967401779324, 1228357967672311928, 1228428267697012852, 865325547805737072, 865325547805737068, 865325547805737064, 1228428269842399320,
  627477705122266497027]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_49 : checkCert 18 2 [(12, 1), (5, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_49 = true := rfl

private def c2_9_58 : Cert :=
  decode [937804873272393928, 1228357692859416700, 1228357967672311928, 937875241420718196, 937383141843665008, 1227797150168055916, 1228427720086585448, 1228428269842399320,
  627477669937894408195]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_58 : checkCert 18 2 [(13, 1), (4, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_58 = true := rfl

private def c2_9_67 : Cert :=
  decode [1009440667162116288, 1228357761513881728, 1009440735881592944, 1227797150168055916, 1228427720086585448, 1009440735881592932, 1226178666906583124, 627478024865569585155]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_67 : checkCert 18 2 [(14, 1), (3, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_67 = true := rfl

private def c2_9_75 : Cert :=
  decode [1081498398039212276, 1228357350404980864, 1228287530273669244, 1227797150168055916, 556034957986559434755]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_75 : checkCert 18 2 [(15, 1), (2, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_75 = true := rfl

private def c2_9_80 : Cert :=
  decode [1154121003677319368, 590909743018146793475]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_80 : checkCert 18 2 [(16, 1), (1, 16), (9, 0), (8, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_9_80 = true := rfl

private def c2_9 : Cert :=
  .V 1 (.cons 1 c2_9_1 (.cons 2 c2_9_2 (.cons 3 c2_9_5 (.cons 4 c2_9_7 (.cons 5 c2_9_9 (.cons 6 c2_9_13 (.cons 7 c2_9_18 (.cons 10 c2_9_29 (.cons 11 c2_9_40 (.cons 12 c2_9_49 (.cons
  13 c2_9_58 (.cons 14 c2_9_67 (.cons 15 c2_9_75 (.cons 16 c2_9_80 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9 : checkCert 18 2 [(9, 0), (8, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_9 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h2_9_1 (checkedVCons h2_9_2 (checkedVCons h2_9_5 (checkedVCons h2_9_7 (checkedVCons h2_9_9 (checkedVCons h2_9_13 (checkedVCons h2_9_18 (checkedVCons h2_9_29
  (checkedVCons h2_9_40 (checkedVCons h2_9_49 (checkedVCons h2_9_58 (checkedVCons h2_9_67 (checkedVCons h2_9_75 (checkedVCons h2_9_80 (by rfl)))))))))))))))

private def c2_10_1 : Cert :=
  decode [1226106170006110208]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_1 : checkCert 18 2 [(1, 1), (16, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_1 = true := rfl

private def c2_10_2 : Cert :=
  decode [1228289659908456552, 1226178600332492884, 627730260666599084035]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_2 : checkCert 18 2 [(2, 1), (15, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_2 = true := rfl

private def c2_10_5 : Cert :=
  decode [1228218744157831272, 627694303337869477891]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_5 : checkCert 18 2 [(3, 1), (14, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_5 = true := rfl

private def c2_10_7 : Cert :=
  decode [1228427651367108712, 627658275640395696131]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_7 : checkCert 18 2 [(4, 1), (13, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_7 = true := rfl

private def c2_10_9 : Cert :=
  decode [1225824417398522156, 1226180796939894940, 1228427651367108712, 627622247942921918467]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_9 : checkCert 18 2 [(5, 1), (12, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_9 = true := rfl

private def c2_10_13 : Cert :=
  decode [1228007637858189420, 369475911770194315459, 1228428267697012852, 721703008920338544, 1225753636941463660, 721703008920338536, 721703008920338532, 1228428269842399328,
  1228428269842399320, 627585861915387117571]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_13 : checkCert 18 2 [(6, 1), (11, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_13 = true := rfl

private def c2_10_23 : Cert :=
  decode [1228428269240516708, 369475595488802638019, 1228428267697012852, 721702391183245424, 721702391183245420, 721632022439067840, 627441817096055425131, 1226105480192589924,
  1228428269842399328, 627441817096055437315]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_23 : checkCert 18 2 [(8, 1), (9, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_23 = true := rfl

private def c2_10_33 : Cert :=
  decode [1228428269842399328, 369475630673174726851, 1228428267697012852, 721702459902722160, 1227726779142177040, 628596110715709818991, 1228427651367108712, 721210359729815652,
  1228428269842399328, 627441781911683348483]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_33 : checkCert 18 2 [(9, 1), (8, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_33 = true := rfl

private def c2_10_43 : Cert :=
  decode [1228428269842399320, 369331726591331403971, 1228428267697012852, 721351097218170992, 721351097218170988, 1228427651367108712, 721351097218170980, 1228428269842399328,
  627441711542939170819]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_43 : checkCert 18 2 [(11, 1), (6, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_43 = true := rfl

private def c2_10_52 : Cert :=
  decode [1081709023835128008, 1226178666906583124, 443082744465411019059, 865395985284006188, 1081709023835128008, 1226180797145415836, 1228357624074928256, 1228428269842399324,
  1226178666906583124, 443082749955385866243]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_52 : checkCert 18 2 [(12, 1), (5, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_52 = true := rfl

private def c2_10_62 : Cert :=
  decode [937804941991805128, 1226180797145415836, 1228357692794404992, 1228428269842399324, 1226178666906583124, 479976237003259783171]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_62 : checkCert 18 2 [(13, 1), (4, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_62 = true := rfl

private def c2_10_68 : Cert :=
  decode [1228217161464479860, 516869720760249223475, 1009862536029733064, 1230543113018806428, 1009933391782674552, 1009511173278072924, 517125053740847474691]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_68 : checkCert 18 2 [(14, 1), (3, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_68 = true := rfl

private def c2_10_75 : Cert :=
  decode [1228357281685504128, 1228287530273669244, 1228427651367108712, 1228428269842399328, 1228427651299999836, 627732229075243116547]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_75 : checkCert 18 2 [(15, 1), (2, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_75 = true := rfl

private def c2_10_81 : Cert :=
  decode [1154121003744428232, 590909778202518882307]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_81 : checkCert 18 2 [(16, 1), (1, 16), (10, 0), (7, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_10_81 = true := rfl

private def c2_10 : Cert :=
  .V 1 (.cons 1 c2_10_1 (.cons 2 c2_10_2 (.cons 3 c2_10_5 (.cons 4 c2_10_7 (.cons 5 c2_10_9 (.cons 6 c2_10_13 (.cons 8 c2_10_23 (.cons 9 c2_10_33 (.cons 11 c2_10_43 (.cons 12
  c2_10_52 (.cons 13 c2_10_62 (.cons 14 c2_10_68 (.cons 15 c2_10_75 (.cons 16 c2_10_81 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10 : checkCert 18 2 [(10, 0), (7, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_10 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h2_10_1 (checkedVCons h2_10_2 (checkedVCons h2_10_5 (checkedVCons h2_10_7 (checkedVCons h2_10_9 (checkedVCons h2_10_13 (checkedVCons h2_10_23 (checkedVCons h2_10_33
  (checkedVCons h2_10_43 (checkedVCons h2_10_52 (checkedVCons h2_10_62 (checkedVCons h2_10_68 (checkedVCons h2_10_75 (checkedVCons h2_10_81 (by rfl)))))))))))))))

private def c2_11_1 : Cert :=
  decode [1226106170006110208]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_1 : checkCert 18 2 [(1, 1), (16, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_1 = true := rfl

private def c2_11_2 : Cert :=
  decode [1228289660510339180, 1226178600332492884, 627730260632239345667]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_2 : checkCert 18 2 [(2, 1), (15, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_2 = true := rfl

private def c2_11_5 : Cert :=
  decode [1225965436682829932, 627694303303509739523]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_5 : checkCert 18 2 [(3, 1), (14, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_5 = true := rfl

private def c2_11_7 : Cert :=
  decode [1225895070214127724, 627658275606035957763]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_7 : checkCert 18 2 [(4, 1), (13, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_7 = true := rfl

private def c2_11_9 : Cert :=
  decode [1226185263303360620, 627622101673515682095, 1226180796939894940, 793760602891092076, 627622247908562180099]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_9 : checkCert 18 2 [(5, 1), (12, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_9 = true := rfl

private def c2_11_14 : Cert :=
  decode [1226185263311749228, 627657884565470447923, 1228428269777387624, 553798885853416655051, 1226180797145415836, 1153696042970382464, 1228428269775290532,
  627550149632661129323, 1226178666906583124, 406081169925827735555]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_14 : checkCert 18 2 [(7, 1), (10, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_14 = true := rfl

private def c2_11_24 : Cert :=
  decode [1228428269842399332, 406369083636188186823, 1153696111689859200, 1228357967672311928, 1228428267697012852, 793759985221107824, 1228428269842399336, 1228428269842399328,
  416608061066791892995]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_24 : checkCert 18 2 [(8, 1), (9, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_24 = true := rfl

private def c2_11_33 : Cert :=
  decode [1228428269842399328, 406369118820560275651, 1153696180409335936, 1228428267697012852, 793760053940584560, 1228428267627806912, 415455139596511217775, 1228428269842399336,
  793267953767678052, 415455139596511229955]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_33 : checkCert 18 2 [(9, 1), (8, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_33 = true := rfl

private def c2_11_43 : Cert :=
  decode [1228289731377299560, 627730188099133638823, 1228428269842399336, 627657884214491091251, 1228428269842399320, 553799237359982610635, 1226180797145415836,
  1153696249128812672, 1228428269842399324, 1226178666906583124, 406189256316884627459]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_43 : checkCert 18 2 [(10, 1), (7, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_43 = true := rfl

private def c2_11_54 : Cert :=
  decode [1228289525151760496, 627730188030414162087, 793479060000211056, 627657884145771614515, 1081638792529838280, 1226180797145415836, 1228357624074928256, 1226178666906583124,
  406261313910922553347]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_54 : checkCert 18 2 [(12, 1), (5, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_54 = true := rfl

private def c2_11_63 : Cert :=
  decode [937805010711216328, 1226180797145415836, 1228357692794404992, 1226178666906583124, 480012261408741793795]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_63 : checkCert 18 2 [(13, 1), (4, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_63 = true := rfl

private def c2_11_68 : Cert :=
  decode [1009581404650340544, 1228357761176240256, 1009581548464439408, 1009581473369817196, 1228428269842399336, 1009581548464439396, 1226178666906583124, 627697290573892302851]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_68 : checkCert 18 2 [(14, 1), (3, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_68 = true := rfl

private def c2_11_76 : Cert :=
  decode [1081990566796984448, 1228287598928134268, 1228428198975438956, 1228428269775290460, 1228428269775290456, 627732516830535755779]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_76 : checkCert 18 2 [(15, 1), (2, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_76 = true := rfl

private def c2_11_82 : Cert :=
  decode [1154121003811537096, 590909813386890971139]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_82 : checkCert 18 2 [(16, 1), (1, 16), (11, 0), (6, 17), (0, 2), (17, 15)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_11_82 = true := rfl

private def c2_11 : Cert :=
  .V 1 (.cons 1 c2_11_1 (.cons 2 c2_11_2 (.cons 3 c2_11_5 (.cons 4 c2_11_7 (.cons 5 c2_11_9 (.cons 7 c2_11_14 (.cons 8 c2_11_24 (.cons 9 c2_11_33 (.cons 10 c2_11_43 (.cons 12
  c2_11_54 (.cons 13 c2_11_63 (.cons 14 c2_11_68 (.cons 15 c2_11_76 (.cons 16 c2_11_82 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11 : checkCert 18 2 [(11, 0), (6, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_11 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h2_11_1 (checkedVCons h2_11_2 (checkedVCons h2_11_5 (checkedVCons h2_11_7 (checkedVCons h2_11_9 (checkedVCons h2_11_14 (checkedVCons h2_11_24 (checkedVCons h2_11_33
  (checkedVCons h2_11_43 (checkedVCons h2_11_54 (checkedVCons h2_11_63 (checkedVCons h2_11_68 (checkedVCons h2_11_76 (checkedVCons h2_11_82 (by rfl)))))))))))))))

private def c2_12 : Cert :=
  decode [1154120797921542344, 590909848571263060035, 1228357623336730752, 1228428198239338608, 1228428269842399320, 627732515696664385599, 1232579823154239788, 1009651773400613064,
  1228217230183956604, 516941783844261992507, 1228357624074928256, 443190836346442745911, 865466147854942476, 865747416673222852, 1230680002887024804, 1226180797007003808,
  1228428269643169888, 1228428269643169880, 443118773122776445231, 1228428269842399320, 443118778752404820015, 1228148993888944232, 627657849030152554799, 1228428269842399324,
  443082749955385856043, 1228428269643169892, 627657954514549344559, 1228428269842399328, 443046721158366892071, 1228428269643169888, 627657989698921433391, 1226105617363239012,
  443010692361347928099, 1228428269643169884, 627658024883293522223, 1225683885934510184, 443340223692773789727, 1228428269643169880, 627586072842371860783, 1225754254678687852,
  443340575158537555995, 1228428266958815348, 1226178666906583124, 443340575089818079251, 1225965436682829936, 627694303269150001167, 1228289660512436328, 630038253154810726411,
  1226106170006110212, 1077250]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12 : checkCert 18 2 [(12, 0), (5, 17), (0, 2), (17, 15)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_12 = true := rfl

private def c2_13_1 : Cert :=
  decode [1226106170006110208]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_1 : checkCert 18 2 [(1, 1), (16, 16), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_13_1 = true := rfl

private def c2_13_2 : Cert :=
  decode [1226178666906583260, 1226178668248760528, 627803477456170520579]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_2 : checkCert 18 2 [(1, 3), (16, 14), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16] c2_13_2 = true := rfl

private def c2_13_5 : Cert :=
  decode [1010012550580142360, 1228428132269228252, 628955274159308410883]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_5 : checkCert 18 2 [(1, 4), (16, 13), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] c2_13_5 = true := rfl

private def c2_13_8 : Cert :=
  decode [1228428269039190512, 1228428269039190440, 1228428269039190380, 628955274159308412931]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_8 : checkCert 18 2 [(1, 5), (16, 12), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] c2_13_8 = true := rfl

private def c2_13_12 : Cert :=
  decode [793839768466358768, 1226105900764037556, 865897362504286632, 1235183666397970796, 1228360097170784464, 627766221191187015683]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_12 : checkCert 18 2 [(1, 6), (16, 11), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c2_13_12 = true := rfl

private def c2_13_18 : Cert :=
  decode [1228428269775290548, 627765900202444065267, 1235113366440378804, 1235113366373269868, 937735060659044632, 1228428269777387956, 1228428132405543144, 628920335666984784043,
  627766221191187015683]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_18 : checkCert 18 2 [(1, 7), (16, 10), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] c2_13_18 = true := rfl

private def c2_13_27 : Cert :=
  decode [1228428269842399800, 1228428267493589184, 628955272648553662891, 1235113366373269868, 1228219429207212252, 1228360097170784464, 1228289660512436372, 628955274159308419075]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_27 : checkCert 18 2 [(1, 8), (16, 9), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] c2_13_27 = true := rfl

private def c2_13_35 : Cert :=
  decode [793839699813990896, 1235113366784311732, 865897293851918760, 1235113366373269868, 1228360097170784836, 1228289730574090604, 1228219293915742428, 628955238974936324267,
  627766221191187015683]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_35 : checkCert 18 2 [(1, 9), (16, 8), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] c2_13_35 = true := rfl

private def c2_13_44 : Cert :=
  decode [1081779804027617340, 937735060659044408, 865818206324129840, 793760612286201900, 1228427651299999924, 1228427651299999920, 627441641170973757483, 1154127188967292964,
  1154127120247816224, 1154127051528339484, 1154127737984909336, 1154127738395951124, 1225965436810756108, 1228289797882183688, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_44 : checkCert 18 2 [(1, 10), (16, 7), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] c2_13_44 = true := rfl

private def c2_13_59 : Cert :=
  decode [1153626370010776120, 1228146791914995892, 628487673855725275635, 1154127737984909748, 865818206324130216, 1154127737917800812, 627662317754679044099]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_59 : checkCert 18 2 [(1, 11), (16, 6), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c2_13_59 = true := rfl

private def c2_13_66 : Cert :=
  decode [1228146860634472944, 1228357966867005720, 1228219428401905884, 1228287598122827984, 1228289797146083476, 628811157906080671747]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_66 : checkCert 18 2 [(1, 12), (16, 5), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] c2_13_66 = true := rfl

private def c2_13_72 : Cert :=
  decode [1228287530273669328, 1228289729296924820, 628811157906080665603]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_72 : checkCert 18 2 [(1, 13), (16, 4), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] c2_13_72 = true := rfl

private def c2_13_75 : Cert :=
  decode [1228357692523872680, 1228427445143666896, 1228357692725199044, 1228289729028489364, 628919138744021295107]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_75 : checkCert 18 2 [(1, 14), (16, 3), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16] c2_13_75 = true := rfl

private def c2_13_80 : Cert :=
  decode [1154121003343872200, 627767025930719987715]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13_80 : checkCert 18 2 [(1, 16), (16, 1), (13, 0), (4, 17), (0, 2), (17, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c2_13_80 = true := rfl

private def c2_13 : Cert :=
  .C 1 (.cons 1 c2_13_1 (.cons 3 c2_13_2 (.cons 4 c2_13_5 (.cons 5 c2_13_8 (.cons 6 c2_13_12 (.cons 7 c2_13_18 (.cons 8 c2_13_27 (.cons 9 c2_13_35 (.cons 10 c2_13_44 (.cons 11
  c2_13_59 (.cons 12 c2_13_66 (.cons 13 c2_13_72 (.cons 14 c2_13_75 (.cons 16 c2_13_80 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13 : checkCert 18 2 [(13, 0), (4, 17), (0, 2), (17, 15)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_13 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_13_1 (checkedCCons h2_13_2 (checkedCCons h2_13_5 (checkedCCons h2_13_8 (checkedCCons h2_13_12 (checkedCCons h2_13_18 (checkedCCons h2_13_27 (checkedCCons h2_13_35
  (checkedCCons h2_13_44 (checkedCCons h2_13_59 (checkedCCons h2_13_66 (checkedCCons h2_13_72 (checkedCCons h2_13_75 (checkedCCons h2_13_80 (by rfl)))))))))))))))

private def c2_14 : Cert :=
  decode [1153907698020974792, 590800815534047758403, 1228217161464480096, 1228217161330262212, 1228217161330262176, 627694933152242866235, 1228357966799896868,
  517085896833247479863, 1009933117374529828, 1228287392834715856, 517085896833247481907, 1228217161464480036, 517085896833247479855, 1009722286019903840, 1009933117374529828,
  517125264847080001579, 1228217163609866664, 1009933117374529828, 517125264847080001575, 1228428269842399728, 1009933117374529828, 517125264847080001571, 1010009870587593272,
  1009728875774804260, 517125264847080001567, 1228428269842399872, 1009728876580110628, 517125299997092352027, 1228428269842399812, 1228428269842399524, 517125299997092352023,
  1228360097103675900, 1228360097772667172, 517125299997092352019, 1226178666906583052, 1226106170006110212, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_14 : checkCert 18 2 [(14, 0), (3, 17), (0, 2), (17, 15)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_14 = true := rfl

private def c2_15 : Cert :=
  decode [1081990984142815296, 1081990984142815288, 1081990984142815284, 1228287598928134784, 628883215500118591539, 1228287530208657760, 554017627094558705711, 1228287597988610472,
  554017627094558705707, 1228287532354044400, 554017627094558705703, 1228287532354044472, 554017627094558705699, 1228428269775291008, 554017627094558705695, 1228428269842399812,
  554017662244571056155, 1228428268904972796, 554017662244571056151, 1226106033773936656, 1226106033773936652, 1226106170006110212, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_15 : checkCert 18 2 [(15, 0), (2, 17), (0, 2), (17, 15)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16] c2_15 = true := rfl

private def c3_3 : Cert :=
  decode [1154120937642197056, 1154120937642197284, 1154120936702673044, 518275937853630320703, 1156158675550603700, 1228287394915090640, 1228219291701149900, 1225965293000589464,
  1228219360552747156, 591953242158934272055, 1225683961834045948, 1228219291833270480, 1228219360552747156, 628848312603006474291, 1225543224345690752, 1228219429205115088,
  1228219429205115028, 628848347753018824751, 1225543224345690752, 1225613593089868356, 1228219429070897716, 1228219223048782332, 1226183064280039920, 1082065544707965136,
  1225965293000589460, 628848347754092574763, 937875594203627872, 1082065544707965136, 1228219429205115028, 628848347753018824743, 937875594203627872, 1225965155364634920,
  1082065544775074000, 1225965434533183648, 1225965293000589460, 628848347753018828835, 1225965155490464036, 1082065544775074000, 1228219223048782320, 628848312535360735439,
  1225965293000589464, 1225965293000589460, 628848347684299352095, 1228219429070897792, 1228219429205115088, 1228219429205115028, 628848347753018824731, 1228428132269228540,
  628955202691052603415, 1225965361525227884, 1226178531613016272, 1226178598052888724, 627803408185864230931, 1226105961767305224, 1154118736406446084, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3 : checkCert 18 3 [(3, 0), (14, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_3 = true := rfl

private def c3_4_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_1 : checkCert 18 3 [(1, 1), (16, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_1 = true := rfl

private def c3_4_2 : Cert :=
  decode [1081779806976147548, 627730188307137562627]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_2 : checkCert 18 3 [(2, 1), (15, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_2 = true := rfl

private def c3_4_4 : Cert :=
  decode [1228216955306049628, 631120311411765413891]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_4 : checkCert 18 3 [(3, 1), (14, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_4 = true := rfl

private def c3_4_6 : Cert :=
  decode [1225895067871543520, 1225894718102307020, 1225894923916804248, 1154118669094944900, 1225894718026809444, 485998675438568744963]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_6 : checkCert 18 3 [(5, 1), (12, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_6 = true := rfl

private def c3_4_12 : Cert :=
  decode [1225894649387155660, 1225894923849695384, 1154118186450092164, 1225894649307332716, 1225894992569172060, 1226106169804783696, 632274467601426427907]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_12 : checkCert 18 3 [(6, 1), (11, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_12 = true := rfl

private def c3_4_19 : Cert :=
  decode [1226178462893539416, 627658025192262732015, 1153204148690026628, 1225894580587855996, 1228219429205115104, 628812318955999856759, 1225894992502063200, 1228148993488586840,
  1226106169804783696, 627658025162197972995]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_19 : checkCert 18 3 [(7, 1), (10, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_19 = true := rfl

private def c3_4_29 : Cert :=
  decode [1225894854996001004, 1153485623666737284, 1225894511868379260, 1225894511868379252, 1225894992434954336, 1225894992711778396, 1225894992434954328, 1226106169804783696,
  627657989977825886211]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_29 : checkCert 18 3 [(8, 1), (9, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_29 = true := rfl

private def c3_4_38 : Cert :=
  decode [1228428063683969120, 627658165723592657135, 1153555992410914948, 1153555099324055676, 1225894443148902516, 648800990623760480, 1225894992367845464, 1226106169804783696,
  627657954793453795331]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_38 : checkCert 18 3 [(9, 1), (8, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_38 = true := rfl

private def c3_4_47 : Cert :=
  decode [1232650192629727332, 627658165689232918767, 1153626361155092612, 1225894374429425788, 1225894374429425780, 1232650192629727468, 627658236268430493799, 1225894992300736608,
  1225894992300736600, 1226106169804783696, 627657919609081708547]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_47 : checkCert 18 3 [(10, 1), (7, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_47 = true := rfl

private def c3_4_58 : Cert :=
  decode [1081639136139804876, 1225894924260737176, 1153696729292734596, 1225894992233627756, 1225894992233627740, 1226106169804783696, 632274332361663983619]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_58 : checkCert 18 3 [(11, 1), (6, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_58 = true := rfl

private def c3_4_65 : Cert :=
  decode [1228149060463034480, 516941777900027250967, 1225895067871543520, 1082065403041153228, 1154120868790599812, 1226106169936904272, 627804499966584426659, 1153767098036846724,
  865817304381587564, 1226106169804783696, 627658275571676231683]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_65 : checkCert 18 3 [(12, 1), (5, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_65 = true := rfl

private def c3_4_76 : Cert :=
  decode [1153907838278500484, 1228217161529491576, 1009933391990292592, 1228146794865688668, 1226106169804783696, 516981184396699641859]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_76 : checkCert 18 3 [(14, 1), (3, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_76 = true := rfl

private def c3_4_82 : Cert :=
  decode [1228287530273669240, 1082065677654818928, 553873546644178341891]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_82 : checkCert 18 3 [(15, 1), (2, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_82 = true := rfl

private def c3_4_85 : Cert :=
  decode [1154121140780728320]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_85 : checkCert 18 3 [(16, 1), (1, 16), (4, 0), (13, 17), (0, 3), (17, 14)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_4_85 = true := rfl

private def c3_4 : Cert :=
  .V 1 (.cons 1 c3_4_1 (.cons 2 c3_4_2 (.cons 3 c3_4_4 (.cons 5 c3_4_6 (.cons 6 c3_4_12 (.cons 7 c3_4_19 (.cons 8 c3_4_29 (.cons 9 c3_4_38 (.cons 10 c3_4_47 (.cons 11 c3_4_58 (.cons
  12 c3_4_65 (.cons 14 c3_4_76 (.cons 15 c3_4_82 (.cons 16 c3_4_85 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4 : checkCert 18 3 [(4, 0), (13, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_4 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h3_4_1 (checkedVCons h3_4_2 (checkedVCons h3_4_4 (checkedVCons h3_4_6 (checkedVCons h3_4_12 (checkedVCons h3_4_19 (checkedVCons h3_4_29 (checkedVCons h3_4_38
  (checkedVCons h3_4_47 (checkedVCons h3_4_58 (checkedVCons h3_4_65 (checkedVCons h3_4_76 (checkedVCons h3_4_82 (checkedVCons h3_4_85 (by rfl)))))))))))))))

private def c3_5_1 : Cert :=
  decode [1154118598967492608]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_1 : checkCert 18 3 [(1, 1), (16, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_1 = true := rfl

private def c3_5_2 : Cert :=
  decode [1226035455586336868, 556323331398980077571]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_2 : checkCert 18 3 [(2, 1), (15, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_2 = true := rfl

private def c3_5_4 : Cert :=
  decode [1228078485560426596, 631156269806787758083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_4 : checkCert 18 3 [(3, 1), (14, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_4 = true := rfl

private def c3_5_6 : Cert :=
  decode [1225824417939914956, 1226035524305813656, 1225824418002108516, 632238437738148272131]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_6 : checkCert 18 3 [(4, 1), (13, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_6 = true := rfl

private def c3_5_10 : Cert :=
  decode [1226106169735577680, 627622172214092105891, 1226035803344470168, 1225824280642977924, 1225824280563220604, 1228078691716759660, 1225824280563220580, 1226106169735577680,
  450259059840063125507]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_10 : checkCert 18 3 [(6, 1), (11, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_10 = true := rfl

private def c3_5_19 : Cert :=
  decode [1153273830505709628, 1225824211843743796, 1228078623064391728, 1225824211843743788, 1225824211843743784, 1228078691716759588, 1225824211843743776, 1228078487707910368,
  627621996331926554655, 1225824623757951000, 1228427994696056852, 360781720704516112, 1226106169735577608, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_19 : checkCert 18 3 [(7, 1), (10, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_19 = true := rfl

private def c3_5_33 : Cert :=
  decode [1153484799299289148, 1153484799299289140, 1228078623064391728, 1228078691716759596, 1228078691718856744, 1228078691716759588, 1225824280093458872, 628776256074120431651,
  1225824623690842140, 1228427994964492312, 1228427994696056852, 1225824623690842128, 1226106169735577608, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_33 : checkCert 18 3 [(8, 1), (9, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_33 = true := rfl

private def c3_5_47 : Cert :=
  decode [1228427994765262944, 627622101742235158827, 1228427994696056924, 516833269743416772887, 1225824486794920160, 1153555168043466884, 1225824074404790396, 1225824623623733348,
  633392313519125311491]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_47 : checkCert 18 3 [(9, 1), (8, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_47 = true := rfl

private def c3_5_56 : Cert :=
  decode [1153625536787644476, 1225824005685313588, 1228078623064391728, 1228078691716759596, 1225824623556952104, 1228078691716759588, 1225824623556624416, 1225824623556952092,
  1228427994964492312, 1228427994696056852, 1225824623556624400, 1226106169735577608, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_56 : checkCert 18 3 [(10, 1), (7, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_56 = true := rfl

private def c3_5_69 : Cert :=
  decode [1009580717455966484, 1225824486794920160, 1081638311493894348, 1226035803344470168, 1153696730177732740, 1225823936965836924, 1228078691716759668, 793760602891092072,
  1228427994696056924, 1225824623489515608, 1226106169735577680, 627621855766236911619]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_69 : checkCert 18 3 [(11, 1), (6, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_69 = true := rfl

private def c3_5_81 : Cert :=
  decode [937734229650571540, 1225824486794920160, 1081779048982249676, 1226035803344470168, 1153836643020177540, 937946090991517796, 1228428267426480220, 1225824623355297880,
  1226106169735577680, 484659805385627027459]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_81 : checkCert 18 3 [(13, 1), (4, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_81 = true := rfl

private def c3_5_91 : Cert :=
  decode [1153907838544838788, 1009933385004679292, 1228078691716759660, 1010002929591189592, 1226106169735577680, 517125299619135236099]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_91 : checkCert 18 3 [(14, 1), (3, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_91 = true := rfl

private def c3_5_97 : Cert :=
  decode [1153978206955569284, 1082065677919060076, 1226106169735577680, 554017661866613938179]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_97 : checkCert 18 3 [(15, 1), (2, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_97 = true := rfl

private def c3_5_101 : Cert :=
  decode [1154121140847837184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_101 : checkCert 18 3 [(16, 1), (1, 16), (5, 0), (12, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_5_101 = true := rfl

private def c3_5 : Cert :=
  .V 1 (.cons 1 c3_5_1 (.cons 2 c3_5_2 (.cons 3 c3_5_4 (.cons 4 c3_5_6 (.cons 6 c3_5_10 (.cons 7 c3_5_19 (.cons 8 c3_5_33 (.cons 9 c3_5_47 (.cons 10 c3_5_56 (.cons 11 c3_5_69 (.cons
  13 c3_5_81 (.cons 14 c3_5_91 (.cons 15 c3_5_97 (.cons 16 c3_5_101 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5 : checkCert 18 3 [(5, 0), (12, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_5 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h3_5_1 (checkedVCons h3_5_2 (checkedVCons h3_5_4 (checkedVCons h3_5_6 (checkedVCons h3_5_10 (checkedVCons h3_5_19 (checkedVCons h3_5_33 (checkedVCons h3_5_47
  (checkedVCons h3_5_56 (checkedVCons h3_5_69 (checkedVCons h3_5_81 (checkedVCons h3_5_91 (checkedVCons h3_5_97 (checkedVCons h3_5_101 (by rfl)))))))))))))))

private def c3_6_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_1 : checkCert 18 3 [(1, 1), (16, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_1 = true := rfl

private def c3_6_2 : Cert :=
  decode [1226035386866860140, 556323296181355546627]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_2 : checkCert 18 3 [(2, 1), (15, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_2 = true := rfl

private def c3_6_4 : Cert :=
  decode [1225965018051444844, 631156234589163227139]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_4 : checkCert 18 3 [(3, 1), (14, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_4 = true := rfl

private def c3_6_6 : Cert :=
  decode [1226180659438026912, 1228148650293657712, 516725605118114795799, 1225894855130218720, 1225894649382830284, 1232656652199925996, 627804497632269699235, 1154118186450092164,
  1226106170006110288, 627658060484009013251]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_6 : checkCert 18 3 [(4, 1), (13, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_6 = true := rfl

private def c3_6_16 : Cert :=
  decode [1225965017783140576, 1226180522061988076, 1226180796939895008, 627804462447897612451, 1226107954295472260, 1228289660510339224, 627586037869292030063, 1228289456432283800,
  627586038035722012775, 1226106170006110288, 633356280390531166211]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_16 : checkCert 18 3 [(5, 1), (12, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_16 = true := rfl

private def c3_6_27 : Cert :=
  decode [1226180796876980384, 1228427926247112804, 516725253721070506263, 1154121074879824004, 1226106170006110288, 627694054098870472939, 1225965017648791776, 1082065677180862564,
  553618741868489607375, 1226035803344470168, 1225683967270060300, 590908511403290658951, 1228008254185996448, 627585967667044943983, 1226180797208330400, 627586178567119046759,
  1226106170006110288, 414519796118564390915]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_27 : checkCert 18 3 [(7, 1), (10, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_27 = true := rfl

private def c3_6_45 : Cert :=
  decode [1226180796876980384, 1228427925909471328, 516725288905442595095, 1228428132405543004, 627694018914498382051, 1228428269842399328, 553618777052861696207,
  1226035803344470168, 1154120385604681896, 590908511289440471175, 1153344267969298556, 1226180797208330400, 590512265200280799343, 1226106170006110288, 415671380550493421571]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_45 : checkCert 18 3 [(8, 1), (9, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_45 = true := rfl

private def c3_6_60 : Cert :=
  decode [1226180796876980384, 1228428269508952156, 516833304927755309335, 1228428132067901536, 627693983730126293219, 1228428269775290460, 553726793075174410447,
  1226035803344470168, 1154120591159132324, 590620667872628705415, 1153555236762878076, 1226180526289846436, 1228289660510339224, 590620667872628707439, 1226106170006110288,
  416824302055133822979]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_60 : checkCert 18 3 [(9, 1), (8, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_60 = true := rfl

private def c3_6_76 : Cert :=
  decode [1154120730745569440, 590656696669614114879, 1153626360682840116, 1228357557567946912, 590656696669614114867, 1225965361728717032, 628955098237447964719,
  1228427926247112864, 590656696669614114859, 1226180797208330400, 369511940567213279271, 1226180797208330400, 369151617790742890531, 1228428063683969320, 627586178464140494879,
  1228008255799035928, 1228428201055813784, 628955274159308408855, 1226178666571038736, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_76 : checkCert 18 3 [(10, 1), (7, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_76 = true := rfl

private def c3_6_97 : Cert :=
  decode [1228008256266371176, 516941777968746727703, 1228219019102847096, 1228219018901520492, 627693878177010028771, 1082065403041153228, 1226035803344470168, 1153767098171064452,
  1225332043031117948, 1228289797949292696, 443298916861984376951, 1226180797208330400, 442938594085581097067, 1226178666906583128, 1226106170006110288, 443334559014236213251]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_97 : checkCert 18 3 [(12, 1), (5, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_97 = true := rfl

private def c3_6_113 : Cert :=
  decode [937875791780511848, 480228047160548002431, 1226106170006110288, 480155989562449987779, 1153837466915176572, 937875791033925748, 937875791033925740, 937945404207792228,
  937945404534947932, 1226178666906583128, 484448102400640696323]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_113 : checkCert 18 3 [(13, 1), (4, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_113 = true := rfl

private def c3_6_124 : Cert :=
  decode [1009862261152088268, 1228289387712807016, 517121535238140332187, 1153907838544838788, 1009933385071788152, 1009933385071788140, 1226106170006110288, 520187536472387104771]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_124 : checkCert 18 3 [(14, 1), (3, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_124 = true := rfl

private def c3_6_132 : Cert :=
  decode [1225754190948532460, 1082065677919060080, 1082065677919060072, 554015023247013189635]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_132 : checkCert 18 3 [(15, 1), (2, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_132 = true := rfl

private def c3_6_136 : Cert :=
  decode [1154121140914946048]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_136 : checkCert 18 3 [(16, 1), (1, 16), (6, 0), (11, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_6_136 = true := rfl

private def c3_6 : Cert :=
  .V 1 (.cons 1 c3_6_1 (.cons 2 c3_6_2 (.cons 3 c3_6_4 (.cons 4 c3_6_6 (.cons 5 c3_6_16 (.cons 7 c3_6_27 (.cons 8 c3_6_45 (.cons 9 c3_6_60 (.cons 10 c3_6_76 (.cons 12 c3_6_97 (.cons
  13 c3_6_113 (.cons 14 c3_6_124 (.cons 15 c3_6_132 (.cons 16 c3_6_136 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6 : checkCert 18 3 [(6, 0), (11, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_6 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h3_6_1 (checkedVCons h3_6_2 (checkedVCons h3_6_4 (checkedVCons h3_6_6 (checkedVCons h3_6_16 (checkedVCons h3_6_27 (checkedVCons h3_6_45 (checkedVCons h3_6_60
  (checkedVCons h3_6_76 (checkedVCons h3_6_97 (checkedVCons h3_6_113 (checkedVCons h3_6_124 (checkedVCons h3_6_132 (checkedVCons h3_6_136 (by rfl)))))))))))))))

private def c3_7_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_1 : checkCert 18 3 [(1, 1), (16, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_1 = true := rfl

private def c3_7_2 : Cert :=
  decode [1154121005690585220, 1226178598119997528, 627730082891460251651]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_2 : checkCert 18 3 [(2, 1), (15, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_2 = true := rfl

private def c3_7_5 : Cert :=
  decode [1154120937440870532, 1225964949332230268, 1226178666906583128, 1226105961767305296, 627694054095548588035]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_5 : checkCert 18 3 [(3, 1), (14, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_5 = true := rfl

private def c3_7_10 : Cert :=
  decode [1225894580525662412, 1225894580453835000, 1226180659366723684, 627730082653156675747, 1226035524305813656, 1153415254922559620, 1228357967269658744, 1228428267294359644,
  1226106170006110288, 632274219319064279043]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_10 : checkCert 18 3 [(4, 1), (13, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_10 = true := rfl

private def c3_7_20 : Cert :=
  decode [1154120935429701900, 627621995948600723519, 1225824211843874868, 1228357967269659208, 628919279448223647795, 1225824211843874860, 1225824211843874856, 1225824211843874852,
  1225824211843874848, 1225824211843874844, 1225824211843874840, 1228428269842399252, 1226178666636050448, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_20 : checkCert 18 3 [(5, 1), (12, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_20 = true := rfl

private def c3_7_35 : Cert :=
  decode [1154120935094157580, 627549973538968438847, 1228357557502935460, 627549974095166703671, 1225683543074996272, 1225683543074930732, 1225683543074930728, 1225683543074930724,
  1225683543074930720, 1225683543074930716, 1227937544061519896, 1228428269842399252, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_35 : checkCert 18 3 [(6, 1), (11, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_35 = true := rfl

private def c3_7_50 : Cert :=
  decode [1153907149203112204, 590548610425726961727, 1225683405636042804, 1228357967269658672, 1225683405636042796, 1225683405636042792, 1225683405636042788, 1228427857525538980,
  627550149735773898787, 1225683886202617884, 1225683886202617880, 1228428269441843220, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_50 : checkCert 18 3 [(8, 1), (9, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_50 = true := rfl

private def c3_7_65 : Cert :=
  decode [1154120662093201572, 590620316406864939071, 1225683336916566068, 1228357967269658672, 1225683336916566060, 1225683336916566056, 1225683817416032420, 590620316406864939047,
  1225683886135509024, 1225683886135509020, 1227937887122032664, 1228428269441843220, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_65 : checkCert 18 3 [(9, 1), (8, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_65 = true := rfl

private def c3_7_80 : Cert :=
  decode [1153696042970382396, 1153696042970382388, 1153696042970382384, 1153696042970382380, 793759916501631016, 793759916501631012, 1225894992510452008, 627550149632795346979,
  1225683886001291292, 793127284931690520, 1228428269842399252, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_80 : checkCert 18 3 [(11, 1), (6, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_80 = true := rfl

private def c3_7_94 : Cert :=
  decode [1153766411714494524, 1225683130758135860, 1228357967269659208, 628919279448223647795, 1225683885934182444, 1225683885934182440, 1228289797882183832, 443298565396220610599,
  1225683885934182432, 1225683885934182428, 1225683885934182424, 1228428269842399252, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_94 : checkCert 18 3 [(12, 1), (5, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_94 = true := rfl

private def c3_7_109 : Cert :=
  decode [1156091405691783228, 1153836780458606644, 1228357967269658672, 937875104577355820, 937875104577355816, 937875104577355812, 1225683885867073568, 1225683885867073564,
  937242473007415320, 1228428267294359572, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_109 : checkCert 18 3 [(13, 1), (4, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_109 = true := rfl

private def c3_7_122 : Cert :=
  decode [1153907838544838788, 1009932698615218300, 1010010351556821092, 1226178666906583128, 1226106170006110288, 517124948187731208195]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_122 : checkCert 18 3 [(14, 1), (3, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_122 = true := rfl

private def c3_7_128 : Cert :=
  decode [1153978206617927812, 1082065746571427940, 1226178666906583128, 554017310435209910275]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_128 : checkCert 18 3 [(15, 1), (2, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_128 = true := rfl

private def c3_7_132 : Cert :=
  decode [1154120454458376192]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_132 : checkCert 18 3 [(16, 1), (1, 16), (7, 0), (10, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_7_132 = true := rfl

private def c3_7 : Cert :=
  .V 1 (.cons 1 c3_7_1 (.cons 2 c3_7_2 (.cons 3 c3_7_5 (.cons 4 c3_7_10 (.cons 5 c3_7_20 (.cons 6 c3_7_35 (.cons 8 c3_7_50 (.cons 9 c3_7_65 (.cons 11 c3_7_80 (.cons 12 c3_7_94 (.cons
  13 c3_7_109 (.cons 14 c3_7_122 (.cons 15 c3_7_128 (.cons 16 c3_7_132 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7 : checkCert 18 3 [(7, 0), (10, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_7 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h3_7_1 (checkedVCons h3_7_2 (checkedVCons h3_7_5 (checkedVCons h3_7_10 (checkedVCons h3_7_20 (checkedVCons h3_7_35 (checkedVCons h3_7_50 (checkedVCons h3_7_65
  (checkedVCons h3_7_80 (checkedVCons h3_7_94 (checkedVCons h3_7_109 (checkedVCons h3_7_122 (checkedVCons h3_7_128 (checkedVCons h3_7_132 (by rfl)))))))))))))))

private def c3_8_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_1 : checkCert 18 3 [(1, 1), (16, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_1 = true := rfl

private def c3_8_2 : Cert :=
  decode [1154121005757694084, 1226106030486782032, 627730331312368652291]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_2 : checkCert 18 3 [(2, 1), (15, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_2 = true := rfl

private def c3_8_5 : Cert :=
  decode [1154120937440870532, 1225964880612819068, 1228428130258059356, 1226178666906583128, 1226105961767305296, 627694018911176501251]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_5 : checkCert 18 3 [(3, 1), (14, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_5 = true := rfl

private def c3_8_11 : Cert :=
  decode [1153485623060398212, 1225894511868641404, 1225894992435216476, 1226106170006110288, 632274183860921573379]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_11 : checkCert 18 3 [(4, 1), (13, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_11 = true := rfl

private def c3_8_16 : Cert :=
  decode [1153485623127507004, 1153485623127506996, 1225824143124463664, 1225824143124463660, 1225824143124463656, 1225824143124463652, 1225824143124463648, 1225824143124463644,
  1228428269842399256, 1228428269842399252, 1226178666636050448, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_16 : checkCert 18 3 [(5, 1), (12, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_16 = true := rfl

private def c3_8_29 : Cert :=
  decode [1153485623194615940, 1225753774380286076, 1225753774380154988, 1226178666906583128, 1226106170006110288, 634438236049642629123]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_29 : checkCert 18 3 [(6, 1), (11, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_29 = true := rfl

private def c3_8_35 : Cert :=
  decode [1153484936738046012, 1225613105611407412, 1225613105611407408, 1225613105611407404, 1225613105611407400, 1225613105611407396, 1225613105611407392, 1226035803407384728,
  295760957919482349599, 1228428269842399256, 1228428269842399252, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_35 : checkCert 18 3 [(7, 1), (10, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_35 = true := rfl

private def c3_8_49 : Cert :=
  decode [1153625742945878076, 1153625742945746996, 1225612899452977200, 1225612899452977196, 1226035248753016992, 590656380388222437419, 1225613517324288036, 1225613517324288032,
  1228428201125019808, 369223710534658951199, 1228428269842399256, 1228428269842399252, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_49 : checkCert 18 3 [(10, 1), (7, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_49 = true := rfl

private def c3_8_64 : Cert :=
  decode [1228428269842399328, 406117198722846689795, 793689616477126848, 1153696111689859204, 1153696111689859196, 1153696111689859188, 793759985221107824, 1225613517257179244,
  793197653675868260, 302468832217014484995]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_64 : checkCert 18 3 [(11, 1), (6, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_64 = true := rfl

private def c3_8_74 : Cert :=
  decode [1153766480433971260, 1225612762014023732, 1228289797882183832, 590728437982193256499, 1225613517190070316, 1225613517190070312, 865255179061624868, 1225613517190070304,
  1225613517190070300, 1228428269842399256, 1228428269842399252, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_74 : checkCert 18 3 [(12, 1), (5, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_74 = true := rfl

private def c3_8_88 : Cert :=
  decode [1153836849178411068, 1153836849178083380, 937875173296832560, 937875173296832556, 937875173296832552, 937312773099552804, 937312773099225120, 937312841751592988,
  1228428269842399256, 937312841751920660, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_88 : checkCert 18 3 [(13, 1), (4, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_88 = true := rfl

private def c3_8_101 : Cert :=
  decode [1153907217922195588, 1009932767334695036, 1009370435789848672, 1226178666906583128, 1226106170006110288, 516797666457095776259]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_101 : checkCert 18 3 [(14, 1), (3, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_101 = true := rfl

private def c3_8_107 : Cert :=
  decode [1153978206685036676, 1228428269842399328, 1226178666906583128, 554017345619581999107]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_107 : checkCert 18 3 [(15, 1), (2, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_107 = true := rfl

private def c3_8_111 : Cert :=
  decode [1154120523177852928]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_111 : checkCert 18 3 [(16, 1), (1, 16), (8, 0), (9, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_8_111 = true := rfl

private def c3_8 : Cert :=
  .V 1 (.cons 1 c3_8_1 (.cons 2 c3_8_2 (.cons 3 c3_8_5 (.cons 4 c3_8_11 (.cons 5 c3_8_16 (.cons 6 c3_8_29 (.cons 7 c3_8_35 (.cons 10 c3_8_49 (.cons 11 c3_8_64 (.cons 12 c3_8_74
  (.cons 13 c3_8_88 (.cons 14 c3_8_101 (.cons 15 c3_8_107 (.cons 16 c3_8_111 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8 : checkCert 18 3 [(8, 0), (9, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_8 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h3_8_1 (checkedVCons h3_8_2 (checkedVCons h3_8_5 (checkedVCons h3_8_11 (checkedVCons h3_8_16 (checkedVCons h3_8_29 (checkedVCons h3_8_35 (checkedVCons h3_8_49
  (checkedVCons h3_8_64 (checkedVCons h3_8_74 (checkedVCons h3_8_88 (checkedVCons h3_8_101 (checkedVCons h3_8_107 (checkedVCons h3_8_111 (by rfl)))))))))))))))

private def c3_9_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_1 : checkCert 18 3 [(1, 1), (16, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_1 = true := rfl

private def c3_9_2 : Cert :=
  decode [1154121005824802948, 1226106030486782032, 627730331312368652291]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_2 : checkCert 18 3 [(2, 1), (15, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_2 = true := rfl

private def c3_9_5 : Cert :=
  decode [1154120937440870532, 1225964811893407868, 631156128969575632899]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_5 : checkCert 18 3 [(3, 1), (14, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_5 = true := rfl

private def c3_9_8 : Cert :=
  decode [1153555992410914948, 1228357694606344632, 627657954892238030975, 1225894992367845476, 1225894992367845468, 1226106170006110288, 632274148676583041027]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_8 : checkCert 18 3 [(4, 1), (13, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_8 = true := rfl

private def c3_9_15 : Cert :=
  decode [1225965086234444000, 1153555991871619204, 1153555991871619196, 1225824623623995492, 633392168383590440963]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_15 : checkCert 18 3 [(5, 1), (12, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_15 = true := rfl

private def c3_9_20 : Cert :=
  decode [1153555991938728068, 1153555991938728060, 1225753705660678252, 1226178666906583128, 1226106170006110288, 634402207252657219587]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_20 : checkCert 18 3 [(6, 1), (11, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_20 = true := rfl

private def c3_9_26 : Cert :=
  decode [1153555305482158140, 1153555305482158132, 1153555305482158128, 1153555305482158124, 649644728425906216, 649644728425906212, 649644728425906208, 1228428201125019808,
  627766111377261856799, 1228428269842399256, 1228428269842399252, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_26 : checkCert 18 3 [(7, 1), (10, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_26 = true := rfl

private def c3_9_40 : Cert :=
  decode [1153555511640588348, 1153555511640522804, 1153555511640588336, 1153555511640588332, 1228286982600327372, 627478092073083602987, 649223134436130852, 649223134436130848,
  1228428201125019808, 332402279981277775903, 1228428269842399256, 1228428269842399252, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_40 : checkCert 18 3 [(10, 1), (7, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_40 = true := rfl

private def c3_9_55 : Cert :=
  decode [1153696180409335868, 1153696180409335860, 1153696180409335856, 1153696180409335852, 793267953767809064, 793267953767677988, 793267953767677984, 793268022420045852,
  1228428269842399256, 1228428269842399252, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_55 : checkCert 18 3 [(11, 1), (6, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_55 = true := rfl

private def c3_9_68 : Cert :=
  decode [1153766549153447996, 1153766549153644596, 1228357967200452852, 628919279173345740851, 865817647978643500, 865325547805737000, 865325547805736996, 865325547805736992,
  1226105548643565596, 1228428269842399256, 1228428269842399252, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_68 : checkCert 18 3 [(12, 1), (5, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_68 = true := rfl

private def c3_9_82 : Cert :=
  decode [1153836917897822268, 1153836917897560116, 937875242016309296, 937875242016309292, 937383141843664936, 937383141843402788, 937383141843402784, 937383210495770652,
  937383210496032792, 1226105548576456724, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_82 : checkCert 18 3 [(13, 1), (4, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_82 = true := rfl

private def c3_9_95 : Cert :=
  decode [1153907286641672324, 1009932836054171772, 1228428269842399324, 1226178666906583128, 1226106170006110288, 516833695254114740227]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_95 : checkCert 18 3 [(14, 1), (3, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_95 = true := rfl

private def c3_9_101 : Cert :=
  decode [1153978206752145540, 1082065746571427932, 1226178666906583128, 554017380803954087939]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_101 : checkCert 18 3 [(15, 1), (2, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_101 = true := rfl

private def c3_9_105 : Cert :=
  decode [1154120591897329664]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_105 : checkCert 18 3 [(16, 1), (1, 16), (9, 0), (8, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_9_105 = true := rfl

private def c3_9 : Cert :=
  .V 1 (.cons 1 c3_9_1 (.cons 2 c3_9_2 (.cons 3 c3_9_5 (.cons 4 c3_9_8 (.cons 5 c3_9_15 (.cons 6 c3_9_20 (.cons 7 c3_9_26 (.cons 10 c3_9_40 (.cons 11 c3_9_55 (.cons 12 c3_9_68 (.cons
  13 c3_9_82 (.cons 14 c3_9_95 (.cons 15 c3_9_101 (.cons 16 c3_9_105 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9 : checkCert 18 3 [(9, 0), (8, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_9 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h3_9_1 (checkedVCons h3_9_2 (checkedVCons h3_9_5 (checkedVCons h3_9_8 (checkedVCons h3_9_15 (checkedVCons h3_9_20 (checkedVCons h3_9_26 (checkedVCons h3_9_40
  (checkedVCons h3_9_55 (checkedVCons h3_9_68 (checkedVCons h3_9_82 (checkedVCons h3_9_95 (checkedVCons h3_9_101 (checkedVCons h3_9_105 (by rfl)))))))))))))))

private def c3_10_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_1 : checkCert 18 3 [(1, 1), (16, 16), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_10_1 = true := rfl

private def c3_10_2 : Cert :=
  decode [1226106170006110456, 1226106170006110388, 627766358733890785283]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_2 : checkCert 18 3 [(1, 2), (16, 15), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16] c3_10_2 = true := rfl

private def c3_10_5 : Cert :=
  decode [1226178666906583464, 1226178666636050796, 1226178666906583392, 1226178666906583332, 627803477456170524675]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_5 : checkCert 18 3 [(1, 4), (16, 13), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c3_10_5 = true := rfl

private def c3_10_10 : Cert :=
  decode [1228428269842399728, 1228428269842399668, 1228428269842399596, 937453579239948640, 1225894992300736804, 1009511179787370776, 628955274159308419075]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_10 : checkCert 18 3 [(1, 5), (16, 12), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c3_10_10 = true := rfl

private def c3_10_17 : Cert :=
  decode [721351165870473712, 1226105754936017332, 1228428201125019808, 628920054226267146667, 1228428267627806924, 628955274159308409199, 1228428267627807360, 1228428267627807084,
  627766289746448355535, 1228289797951389844, 628955274159308419075]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_17 : checkCert 18 3 [(1, 6), (16, 11), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c3_10_17 = true := rfl

private def c3_10_28 : Cert :=
  decode [1081568771677749308, 1009511179787370552, 1081779877843173580, 1228289660512436376, 627766005686807302199, 1226035803407384728, 443082744423467976755, 721351165870473260,
  1226180865323827364, 369259739331711469607, 1082065265535090892, 1226106029948272808, 369547934248646742051, 1082065265535090892, 1228289660512436376, 627586178464140496923,
  1226180865323827364, 628776255766091794455, 1225894992770892024, 1226180659769376928, 369547934428095844371, 1225965361722228748, 1228289797882183688, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_28 : checkCert 18 3 [(1, 7), (16, 10), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] c3_10_28 = true := rfl

private def c3_10_52 : Cert :=
  decode [1081568771677749308, 1009511179787370552, 937453510587580468, 1228289731377299608, 443082709273455626291, 721351097218105388, 1228428201122922660, 369259704181699119143,
  1226035729789354148, 627766076158563584035, 1225754254812512280, 1228289731377299608, 627622207260991686679, 1225894992300736528, 1225965361722228748, 1228289660510339080, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_52 : checkCert 18 3 [(1, 8), (16, 9), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] c3_10_52 = true := rfl

private def c3_10_69 : Cert :=
  decode [1228428198975438908, 1009511104631734328, 937453510587580468, 1228289797882183832, 443082709273455626291, 721351097218105388, 1228428201122922660, 369511659470227245095,
  1082065265535090892, 1226035248753017000, 369511940635999866915, 1228427925643133276, 369511940567347496987, 1228427994964492728, 1228289797882183832, 628955272751632879639,
  1228289797750063256, 628955272751632877587, 1225965436206776332, 1228289797949292552, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_69 : checkCert 18 3 [(1, 9), (16, 8), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] c3_10_69 = true := rfl

private def c3_10_90 : Cert :=
  decode [1081568771610640444, 1009511104631734328, 937453510587580468, 1228289797951389848, 443082709273455626291, 721351097218105388, 1226035729856528548, 369511659470227245095,
  1226035111918043300, 627513804519924303907, 1225753636941201432, 1228289797951389848, 627621890910880532503, 1225894374429425680, 1225965436810756108, 1226035803407384584, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_90 : checkCert 18 3 [(1, 10), (16, 7), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] c3_10_90 = true := rfl

private def c3_10_107 : Cert :=
  decode [1081568771677749308, 1009511179787370552, 1228357692794405068, 1228289729028489368, 628919138710735294519, 865607022790574428, 1226035111918174368, 444236757778555736115,
  937875379463651676, 1225472711720566960, 627442063241738457135, 1228287530208657612, 627441782110292019239, 1226035111918043300, 627513804519924303907, 1225753636941201432,
  1228289729162707096, 627621890910880532503, 1225894374429425680, 1225965436810756108, 1226035803344470024, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_107 : checkCert 18 3 [(1, 11), (16, 6), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c3_10_107 = true := rfl

private def c3_10_129 : Cert :=
  decode [1228287530273669180, 1009932904779939896, 937875310735786036, 1228357967401779836, 628919279448223647795, 1153625949104111660, 1153625811665289252, 1225612899452977184,
  1225753636941201432, 1228357967403876988, 628919279448223647767, 1225894374429425680, 1225965436206776332, 1228289729296924680, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_129 : checkCert 18 3 [(1, 12), (16, 5), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c3_10_129 = true := rfl

private def c3_10_144 : Cert :=
  decode [1228357486635975076, 627585862154697312695, 1228357761109131440, 590800815193671600407, 1228357763390833064, 1228357763256615204, 627694303581608874211,
  1081990498815705296, 1228357486031995100, 628919033123259287759, 1228289728827163060, 628919279240991475867, 1226035803344470164, 628919279240991488003]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_144 : checkCert 18 3 [(1, 13), (16, 4), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c3_10_144 = true := rfl

private def c3_10_158 : Cert :=
  decode [1156090987542743392, 1154120660551795052, 1154121006296662164, 591810604264353435991, 1153626361155092772, 1153907838544838936, 1154120935228375332, 591810639999555078415,
  1154120937440870620, 1153978207224004816, 1154121006296662164, 591810745001841803267]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_158 : checkCert 18 3 [(1, 15), (16, 2), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16] c3_10_158 = true := rfl

private def c3_10_170 : Cert :=
  decode [1154120660616806400]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_170 : checkCert 18 3 [(1, 16), (16, 1), (10, 0), (7, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_10_170 = true := rfl

private def c3_10 : Cert :=
  .C 1 (.cons 1 c3_10_1 (.cons 2 c3_10_2 (.cons 4 c3_10_5 (.cons 5 c3_10_10 (.cons 6 c3_10_17 (.cons 7 c3_10_28 (.cons 8 c3_10_52 (.cons 9 c3_10_69 (.cons 10 c3_10_90 (.cons 11
  c3_10_107 (.cons 12 c3_10_129 (.cons 13 c3_10_144 (.cons 15 c3_10_158 (.cons 16 c3_10_170 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10 : checkCert 18 3 [(10, 0), (7, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_10_1 (checkedCCons h3_10_2 (checkedCCons h3_10_5 (checkedCCons h3_10_10 (checkedCCons h3_10_17 (checkedCCons h3_10_28 (checkedCCons h3_10_52 (checkedCCons h3_10_69
  (checkedCCons h3_10_90 (checkedCCons h3_10_107 (checkedCCons h3_10_129 (checkedCCons h3_10_144 (checkedCCons h3_10_158 (checkedCCons h3_10_170 (by rfl)))))))))))))))

private def c3_11_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_1 : checkCert 18 3 [(1, 1), (16, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_1 = true := rfl

private def c3_11_2 : Cert :=
  decode [1154121005959020676, 1226106030486782032, 627730331312368652291]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_2 : checkCert 18 3 [(2, 1), (15, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_2 = true := rfl

private def c3_11_5 : Cert :=
  decode [1225965436139667564, 631156058667470555139]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_5 : checkCert 18 3 [(3, 1), (14, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_5 = true := rfl

private def c3_11_7 : Cert :=
  decode [1154120729069944964, 1225894992233627756, 1225894992233627740, 1226106170006110288, 632274078374477963267]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_7 : checkCert 18 3 [(4, 1), (13, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_7 = true := rfl

private def c3_11_12 : Cert :=
  decode [1009581548464439404, 1228428269842399324, 517121500125809611031, 1225965436139667560, 627694124083181521123, 1226184988836495664, 1228287530141548668,
  554017662109279588559, 1226035803138949272, 1154118118009077892, 1228289456432283800, 627622207226631948399, 1228289456432283800, 627622207226631948391, 1226106170006110288,
  633392098081485373443]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_12 : checkCert 18 3 [(5, 1), (12, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_12 = true := rfl

private def c3_11_28 : Cert :=
  decode [1009581548464439396, 516761634368085035287, 1154120729271271556, 1226106170006110288, 627694053714638672107, 1225965436408103136, 1082065746172969300, 1082065677247971428,
  553655122515504140495, 1226035803344470168, 1154120729204162756, 590909813386890971271, 1225683199477874812, 1228428201122922656, 627549798132537624695, 1226180797208330400,
  627550149632661129327, 1226178666906583128, 1226106170006110288, 369342851217086240771]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_28 : checkCert 18 3 [(7, 1), (10, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_28 = true := rfl

private def c3_11_48 : Cert :=
  decode [1154120729204162692, 1226106170006110288, 627804568138452832419, 1154120729336283268, 627694018530266583279, 1154120729134956812, 590909813420176967815,
  1225612830733697148, 1228219428869570784, 628955273060870522999, 1226180797208330400, 627513769335652878447, 1009581548464439572, 628955274159308408931, 1226178666906583128,
  1226106170006110288, 416608052307206094851]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_48 : checkCert 18 3 [(8, 1), (9, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_48 = true := rfl

private def c3_11_65 : Cert :=
  decode [1154120729134956812, 590909813420176967743, 1225401861940117556, 1228357967470985512, 628919279448223647795, 811435733629284396, 793760053940715680, 627405753313340164139,
  1082065677919060172, 1226035729722310820, 406405147617646350375, 1226180797208330400, 627765970639907719203, 1226180797208330400, 627765970639907719199, 811435733629284376,
  1228428267627806924, 628955274159308408855, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_65 : checkCert 18 3 [(9, 1), (8, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_65 = true := rfl

private def c3_11_86 : Cert :=
  decode [1154120728866521284, 590909813386890971199, 1153696249128878132, 1228357832445853856, 627405718128968075315, 1228428201122922656, 406405182801984882735,
  1228428201125019808, 406405182801984882731, 1228289729162707104, 406189221126103631911, 1226180797208330400, 406189221126103631907, 1226180797208330400, 406189256276115982367,
  1009581548061786388, 628955274159308408859, 1082065746575622348, 628955274159308408855, 1226178666906583056, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_86 : checkCert 18 3 [(10, 1), (7, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_86 = true := rfl

private def c3_11_108 : Cert :=
  decode [1009581198498005268, 1226180728358830240, 1225965436139667564, 627693912942790578403, 1082065403041153228, 1226035803344470168, 1154120729000738948, 1153767098921910396,
  1228289797949292696, 406261278720074451063, 1226178666906583128, 1226106170006110288, 406261313909815265283]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_108 : checkCert 18 3 [(12, 1), (5, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_108 = true := rfl

private def c3_11_121 : Cert :=
  decode [937734641966907668, 1228357692794404988, 631156058423731161315, 1081779877910282444, 937734641966907668, 1226180728358830304, 1154120866372583556, 1226106170006110288,
  480012261406527201443, 1154120866372583556, 1226106170006110288, 480012261406527205379]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_121 : checkCert 18 3 [(13, 1), (4, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_121 = true := rfl

private def c3_11_133 : Cert :=
  decode [1153907838544838788, 1009932973493125244, 1226178666906583128, 1226106170006110288, 516905752848152666115]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_133 : checkCert 18 3 [(14, 1), (3, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_133 = true := rfl

private def c3_11_138 : Cert :=
  decode [1081639135925633280, 1228428269842399324, 553799237321193689091]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_138 : checkCert 18 3 [(15, 1), (2, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_138 = true := rfl

private def c3_11_141 : Cert :=
  decode [1154121006361673888, 591846744462053083139]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_141 : checkCert 18 3 [(16, 1), (1, 16), (11, 0), (6, 17), (0, 3), (17, 14)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_11_141 = true := rfl

private def c3_11 : Cert :=
  .V 1 (.cons 1 c3_11_1 (.cons 2 c3_11_2 (.cons 3 c3_11_5 (.cons 4 c3_11_7 (.cons 5 c3_11_12 (.cons 7 c3_11_28 (.cons 8 c3_11_48 (.cons 9 c3_11_65 (.cons 10 c3_11_86 (.cons 12
  c3_11_108 (.cons 13 c3_11_121 (.cons 14 c3_11_133 (.cons 15 c3_11_138 (.cons 16 c3_11_141 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11 : checkCert 18 3 [(11, 0), (6, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_11 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h3_11_1 (checkedVCons h3_11_2 (checkedVCons h3_11_5 (checkedVCons h3_11_7 (checkedVCons h3_11_12 (checkedVCons h3_11_28 (checkedVCons h3_11_48 (checkedVCons h3_11_65
  (checkedVCons h3_11_86 (checkedVCons h3_11_108 (checkedVCons h3_11_121 (checkedVCons h3_11_133 (checkedVCons h3_11_138 (checkedVCons h3_11_141 (by rfl)))))))))))))))

private def c3_12_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_1 : checkCert 18 3 [(1, 1), (16, 16), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_12_1 = true := rfl

private def c3_12_2 : Cert :=
  decode [1226106170006110464, 1226106170006110396, 627766358665171308547]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_2 : checkCert 18 3 [(1, 2), (16, 15), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16] c3_12_2 = true := rfl

private def c3_12_5 : Cert :=
  decode [1226105892240621860, 1009651910766297368, 1226178666571039156, 553835233508673456335, 627803477456170522627]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_5 : checkCert 18 3 [(1, 4), (16, 13), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c3_12_5 = true := rfl

private def c3_12_10 : Cert :=
  decode [865466353946264048, 865887810497085876, 865607091434553696, 1225894992166519076, 865677466218463800, 443226859611543832855, 628955274159308417027]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_10 : checkCert 18 3 [(1, 5), (16, 12), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c3_12_10 = true := rfl

private def c3_12_17 : Cert :=
  decode [865395985202086456, 865184878969553404, 865466353946329584, 1226105754801799604, 865466362536133104, 1081709229997424848, 1228289797949292692, 443190830814524873055,
  628955274159308417027]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_17 : checkCert 18 3 [(1, 6), (16, 11), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c3_12_17 = true := rfl

private def c3_12_26 : Cert :=
  decode [1081709509166104636, 1009651917275725880, 865607091434553396, 1228360097908981936, 627765935386816153647, 865677466218463508, 627765935598376847403, 1226105548643762212,
  1226105617363238944, 865888497088200732, 1225754254678294552, 1225894992166518800, 1225965361722228748, 1226035803407384584, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_26 : checkCert 18 3 [(1, 7), (16, 10), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] c3_12_26 = true := rfl

private def c3_12_41 : Cert :=
  decode [1228428198975438908, 1009651917275725880, 865607022782185524, 865466285293895724, 865395916549718056, 865325547805540388, 1226105961228796140, 448929260932936239139,
  865817510539493404, 1225754254678294552, 1225894992166518800, 1225965361722228748, 1228289797949292552, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_41 : checkCert 18 3 [(1, 8), (16, 9), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] c3_12_41 = true := rfl

private def c3_12_55 : Cert :=
  decode [1081709509098995772, 1009651842120089656, 865607022782251060, 865466285293895724, 865395916549718056, 1228428267560698132, 1228428201122922660, 443298635765065453607,
  865817579258970144, 865817510539493404, 865818196996063256, 865818196861845520, 1225965436810756108, 1228289797882183688, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_55 : checkCert 18 3 [(1, 9), (16, 8), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] c3_12_55 = true := rfl

private def c3_12_70 : Cert :=
  decode [1081709509098995772, 1009651917275725880, 865607022782185524, 865466285293895724, 1227585425463052328, 865817647978446884, 865817579258970144, 865817510539493404,
  865818196996063256, 1225894992166518800, 1225965436810756108, 1226035803407384584, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_70 : checkCert 18 3 [(1, 10), (16, 7), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] c3_12_70 = true := rfl

private def c3_12_83 : Cert :=
  decode [1228287598926037052, 1009651842120089656, 865607022782185524, 865817785417465900, 865817716697923624, 865817647978446884, 865817579258970144, 865817510539493404,
  865818196996063256, 865818196861845520, 1225965436072558604, 1228289797949292552, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_83 : checkCert 18 3 [(1, 11), (16, 6), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c3_12_83 = true := rfl

private def c3_12_96 : Cert :=
  decode [1228217161529491736, 1225965436072558812, 1228287530273669328, 1228289729296924820, 628919279309710958595]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_96 : checkCert 18 3 [(1, 12), (16, 5), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c3_12_96 = true := rfl

private def c3_12_101 : Cert :=
  decode [1081709509166104636, 1009651842113929272, 1225753499502641592, 443298917245310208055, 865817785417400364, 865817716697923624, 865817647978446884, 865817579258970144,
  865817510539493404, 865818196996063256, 865818196861845520, 1225964605735174156, 1226035802669187080, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_101 : checkCert 18 3 [(1, 13), (16, 4), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c3_12_101 = true := rfl

private def c3_12_115 : Cert :=
  decode [1153767098171064756, 1154120797854433548, 1153978206953472208, 1154120797923639444, 590909848604549062659]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_115 : checkCert 18 3 [(1, 15), (16, 2), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16] c3_12_115 = true := rfl

private def c3_12_120 : Cert :=
  decode [1153766961470046400, 627767453778182146051]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_120 : checkCert 18 3 [(1, 16), (16, 1), (12, 0), (5, 17), (0, 3), (17, 14)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_12_120 = true := rfl

private def c3_12 : Cert :=
  .C 1 (.cons 1 c3_12_1 (.cons 2 c3_12_2 (.cons 4 c3_12_5 (.cons 5 c3_12_10 (.cons 6 c3_12_17 (.cons 7 c3_12_26 (.cons 8 c3_12_41 (.cons 9 c3_12_55 (.cons 10 c3_12_70 (.cons 11
  c3_12_83 (.cons 12 c3_12_96 (.cons 13 c3_12_101 (.cons 15 c3_12_115 (.cons 16 c3_12_120 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12 : checkCert 18 3 [(12, 0), (5, 17), (0, 3), (17, 14)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_12 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_12_1 (checkedCCons h3_12_2 (checkedCCons h3_12_5 (checkedCCons h3_12_10 (checkedCCons h3_12_17 (checkedCCons h3_12_26 (checkedCCons h3_12_41 (checkedCCons h3_12_55
  (checkedCCons h3_12_70 (checkedCCons h3_12_83 (checkedCCons h3_12_96 (checkedCCons h3_12_101 (checkedCCons h3_12_115 (checkedCCons h3_12_120 (by rfl)))))))))))))))

private def c3_13_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_1 : checkCert 18 3 [(1, 1), (16, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_1 = true := rfl

private def c3_13_2 : Cert :=
  decode [1228289660512436316, 556323368504544724995]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_2 : checkCert 18 3 [(2, 1), (15, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_2 = true := rfl

private def c3_13_4 : Cert :=
  decode [1154120937440870532, 1225965229847019644, 1225965436810756208, 1226178666906583128, 1226105961767305296, 627694303234790270979]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_4 : checkCert 18 3 [(3, 1), (14, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_4 = true := rfl

private def c3_13_10 : Cert :=
  decode [1153837466848067644, 937875790966816820, 937875790966816816, 937875790966816812, 937875790966816808, 1225824623355822116, 937875790966816800, 1228289456432283800,
  627622207157912471583, 1228428269842399256, 1228289660512436376, 627766181608499972119, 1226178666636050448, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_10 : checkCert 18 3 [(5, 1), (12, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_10 = true := rfl

private def c3_13_25 : Cert :=
  decode [1153837466915176580, 937875791033925756, 937875791033925740, 937945404534947932, 937945404534947928, 1226106170006110288, 484623818578322272259]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_25 : checkCert 18 3 [(6, 1), (11, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_25 = true := rfl

private def c3_13_32 : Cert :=
  decode [1153836780458606652, 937875104577355828, 937875104577355824, 937875104577355820, 937875104577355816, 937875104577355812, 937875104577355808, 937523947984519660,
  480228398656577865759, 937242473007415320, 937242473007415316, 937242473007415312, 1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_32 : checkCert 18 3 [(7, 1), (10, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_32 = true := rfl

private def c3_13_46 : Cert :=
  decode [1225964879807840492, 937312841751593052, 627513698868191563963, 1153836849178083460, 937875173296832636, 937875173296832628, 937875173296832620, 1226105961228796140,
  627766076369184753767, 937312841751593052, 484705865130204739587]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_46 : checkCert 18 3 [(8, 1), (9, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_46 = true := rfl

private def c3_13_57 : Cert :=
  decode [937383210496032868, 937383210495770720, 627693983277242126575, 1153836917897560196, 937875242016309372, 937875242016309364, 937946091662868644, 479940203773968779367,
  937383210495770720, 937383210495770712, 1226106170006110288, 627477670071172612099]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_57 : checkCert 18 3 [(9, 1), (8, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_57 = true := rfl

private def c3_13_69 : Cert :=
  decode [1153836986617036860, 937875310735786036, 937875310735786032, 937875310735786028, 1228428061538582804, 1228428200921596064, 480192159096823091243, 937453510587580452,
  937453510587580448, 937453166990197228, 627766005686807300127, 937593835759075748, 628955274159308408859, 937453579239948308, 937735060256391444, 627803477456170518547,
  1226106170006110216, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_69 : checkCert 18 3 [(10, 1), (7, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_69 = true := rfl

private def c3_13_87 : Cert :=
  decode [937734641966907668, 1234761325644292320, 937523948063948996, 937523948063948960, 1153837055336513668, 1226106170006110288, 480012261406527205379]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_87 : checkCert 18 3 [(11, 1), (6, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_87 = true := rfl

private def c3_13_94 : Cert :=
  decode [937594316803801528, 1154120797921542276, 1228146792449769596, 480048290204653459627, 1153837124055990404, 937875448174739580, 1226035803344470168, 480048290164925007975,
  937594316728303708, 485853259527163488259]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_94 : checkCert 18 3 [(12, 1), (5, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_94 = true := rfl

private def c3_13_104 : Cert :=
  decode [1153837261494878340, 937734985564225660, 1226178666906583128, 1226106170006110288, 480120351091790454787]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_104 : checkCert 18 3 [(14, 1), (3, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_104 = true := rfl

private def c3_13_109 : Cert :=
  decode [1153977930267885700, 1081779877910282328, 553871297490064510979]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_109 : checkCert 18 3 [(15, 1), (2, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_109 = true := rfl

private def c3_13_112 : Cert :=
  decode [1153837469800660992]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13_112 : checkCert 18 3 [(16, 1), (1, 16), (13, 0), (4, 17), (0, 3), (17, 14)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] c3_13_112 = true := rfl

private def c3_13 : Cert :=
  .V 1 (.cons 1 c3_13_1 (.cons 2 c3_13_2 (.cons 3 c3_13_4 (.cons 5 c3_13_10 (.cons 6 c3_13_25 (.cons 7 c3_13_32 (.cons 8 c3_13_46 (.cons 9 c3_13_57 (.cons 10 c3_13_69 (.cons 11
  c3_13_87 (.cons 12 c3_13_94 (.cons 14 c3_13_104 (.cons 15 c3_13_109 (.cons 16 c3_13_112 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_13 : checkCert 18 3 [(13, 0), (4, 17), (0, 3), (17, 14)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_13 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h3_13_1 (checkedVCons h3_13_2 (checkedVCons h3_13_4 (checkedVCons h3_13_10 (checkedVCons h3_13_25 (checkedVCons h3_13_32 (checkedVCons h3_13_46 (checkedVCons h3_13_57
  (checkedVCons h3_13_69 (checkedVCons h3_13_87 (checkedVCons h3_13_94 (checkedVCons h3_13_104 (checkedVCons h3_13_109 (checkedVCons h3_13_112 (by rfl)))))))))))))))

private def c3_14 : Cert :=
  decode [1153907838544838720, 1153907838209294760, 1153907838410621124, 517085896833247481919, 1228217161263153444, 1228287392767606992, 1228217092677894348, 1228217161529491604,
  517085896833247486007, 1009932904779940408, 628847186703099627571, 1009722210857976160, 1009933384937570596, 1009862948350460112, 1228289797949292692, 517085896833247485999,
  1009722210858041696, 1009933117375185188, 1009863021293600976, 1226035803407384724, 517085896833247485995, 1228428130255962536, 1228428130255962464, 1009933384937570596,
  1009863021293600976, 1226035802539163796, 517085896833247488039, 1009581548531548656, 1009722210857976160, 1009933384937570596, 1009863021360709840, 1226035803407384724,
  517085896833247488035, 1009722279510409568, 1009728876580765988, 1009863021360709840, 1226035803407384724, 627766255241721290783, 1009722279510344032, 1010003684962271524,
  1009863021360709840, 1228289797949292692, 627766255241721290779, 1009722279510344032, 1010003684962271524, 1009863021360709840, 1228428201055813780, 627766255241721290775,
  1226178666906583392, 1009863021360709840, 1226178598119997592, 1226178598119997588, 627766255241721290771, 1226106170006110216, 1154118876059992068, 1077249]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_14 : checkCert 18 3 [(14, 0), (3, 17), (0, 3), (17, 14)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] c3_14 = true := rfl

private def c4_4_1 : Cert :=
  decode [1154118667686969344]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_1 : checkCert 18 4 [(1, 1), (16, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_1 = true := rfl

private def c4_4_2 : Cert :=
  decode [1082061073718313088, 1082061073718313044, 556179323996296187907]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_2 : checkCert 18 4 [(2, 1), (15, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_2 = true := rfl

private def c4_4_5 : Cert :=
  decode [1225894855270662276, 1154118736473555024, 483582493172224233475]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_5 : checkCert 18 4 [(3, 1), (14, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_5 = true := rfl

private def c4_4_8 : Cert :=
  decode [948932147513991356, 1228428063683969128, 627658095669488390423, 1225894855197393120, 942453818764103884, 1225894923916869784, 1225894718026875012, 1225894718026874976,
  1154118876059992144, 485853435450097678339]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_8 : checkCert 18 4 [(5, 1), (12, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_8 = true := rfl

private def c4_4_18 : Cert :=
  decode [1225894649307463800, 1226178462895636572, 1226105893047828564, 483690368491408333079, 1226178462759321692, 1226105893047828564, 627658165898579022051, 1153978207022678148,
  1154118876059992144, 482536320021741703371, 942313012554109084, 1225894649307463812, 1155457394028644480, 940199749118855272, 1226105893047828564, 1154118876059992144,
  484844630199825876995]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_18 : checkCert 18 4 [(6, 1), (11, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_18 = true := rfl

private def c4_4_35 : Cert :=
  decode [1228148991607242872, 1228148991743557728, 483690333307036242199, 1225894855063044320, 946687286561939660, 1154120868790599812, 1228148925169467488, 627658201219282768031,
  1225894923782783128, 1156097172357056644, 1154118876059992144, 484703890719713015811]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_35 : checkCert 18 4 [(7, 1), (10, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_35 = true := rfl

private def c4_4_47 : Cert :=
  decode [1226178462759321692, 627658165898579020003, 1153978207022678144, 1226105893047828564, 554017662143639326927, 946821160686330008, 1225894511868641412, 1155738731566401664,
  1225894511868641400, 1154118876059992144, 484705016345849247747]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_47 : checkCert 18 4 [(8, 1), (9, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_47 = true := rfl

private def c4_4_58 : Cert :=
  decode [1226178462759321692, 627658165898579020003, 1153978207022678144, 1226105893047828564, 554017662143639326927, 1228289525151760480, 484772570478806042779,
  1155809724355905668, 1225894992837935296, 591774259224798824579, 1228287326195613900, 1153555855238299828, 1228289525151760536, 484844492655746357371, 1228148991743558000,
  1225895065919029412, 627658236092504608867, 1154118876059992144, 484844492694401073155]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_58 : checkCert 18 4 [(9, 1), (8, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_58 = true := rfl

private def c4_4_77 : Cert :=
  decode [1155880093100083260, 1155879469054756920, 1155879469054756912, 1228149060460937656, 627658236058178422831, 1225894855465697504, 1228149060395925660, 590656696600894640171,
  1228149060460937852, 628955273060870522919, 940200092112259104, 1228148785585127628, 1228289525151760536, 628812178219585245215, 1225894992300868024, 627658236058178422811,
  940200092112259092, 1226105893047828492, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_77 : checkCert 18 4 [(10, 1), (7, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_77 = true := rfl

private def c4_4_97 : Cert :=
  decode [1153907424080625792, 1228428063683969128, 484844494960063418647, 1228428063683969128, 484736408569006524643, 1228428063616860264, 484844494960063416527, 946821426720743576,
  1153696729292734596, 1228289797750063256, 406405428645879351403, 1154118876059992144, 484844494960063428611]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_97 : checkCert 18 4 [(11, 1), (6, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_97 = true := rfl

private def c4_4_110 : Cert :=
  decode [1153767098036846652, 1153767098036846648, 1153767098036846640, 865818196861845548, 865818196861845544, 865818197197390460, 1228148993687617740, 1228289525151760536,
  628812318957073602599, 865818196861845536, 1228148993754726624, 1228148924968140956, 481382447092757172255, 865888496886546456, 1226178666906583060, 1226105893047828492,
  1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_110 : checkCert 18 4 [(12, 1), (5, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_110 = true := rfl

private def c4_4_128 : Cert :=
  decode [1014370814895788236, 1014232482589118616, 1153907838544838788, 1228217230181859444, 1228428130258059684, 517085893537933822063, 1010002860938821712, 517121464800676687875]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_128 : checkCert 18 4 [(14, 1), (3, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_128 = true := rfl

private def c4_4_136 : Cert :=
  decode [1086357972877906192, 1081990984142815360, 1226105893047828564, 1154118876059992144, 556181500718236049411]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_136 : checkCert 18 4 [(15, 1), (2, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_136 = true := rfl

private def c4_4_141 : Cert :=
  decode [1154121140780728320]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_141 : checkCert 18 4 [(16, 1), (1, 16), (4, 0), (13, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_4_141 = true := rfl

private def c4_4 : Cert :=
  .V 1 (.cons 1 c4_4_1 (.cons 2 c4_4_2 (.cons 3 c4_4_5 (.cons 5 c4_4_8 (.cons 6 c4_4_18 (.cons 7 c4_4_35 (.cons 8 c4_4_47 (.cons 9 c4_4_58 (.cons 10 c4_4_77 (.cons 11 c4_4_97 (.cons
  12 c4_4_110 (.cons 14 c4_4_128 (.cons 15 c4_4_136 (.cons 16 c4_4_141 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4 : checkCert 18 4 [(4, 0), (13, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c4_4 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h4_4_1 (checkedVCons h4_4_2 (checkedVCons h4_4_5 (checkedVCons h4_4_8 (checkedVCons h4_4_18 (checkedVCons h4_4_35 (checkedVCons h4_4_47 (checkedVCons h4_4_58
  (checkedVCons h4_4_77 (checkedVCons h4_4_97 (checkedVCons h4_4_110 (checkedVCons h4_4_128 (checkedVCons h4_4_136 (checkedVCons h4_4_141 (by rfl)))))))))))))))

private def c4_5_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_1 : checkCert 18 4 [(1, 1), (16, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_1 = true := rfl

private def c4_5_2 : Cert :=
  decode [1153980406312272004, 1228287530208657504, 1226035800991400028, 556143296265536411651]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_2 : checkCert 18 4 [(2, 1), (15, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_2 = true := rfl

private def c4_5_6 : Cert :=
  decode [1225965086770921604, 1016765555319052416, 1226105961429794900, 1154118736135913552, 520583964495153471491]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_6 : checkCert 18 4 [(3, 1), (14, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_6 = true := rfl

private def c4_5_11 : Cert :=
  decode [1228148991743557728, 447806850048009963687, 1154121141386805380, 1225824418002174080, 1225824418002108516, 1225824418002108512, 447806849910571018243]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_11 : checkCert 18 4 [(4, 1), (13, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_11 = true := rfl

private def c4_5_18 : Cert :=
  decode [1225824280563286076, 1228078281558132792, 1225824280563220528, 1228289797949292696, 627622031648402442287, 1225824280563220520, 1225824280563220516, 1225824280563220512,
  1225824280563220508, 1228289660510339224, 627622207398464194587, 1225824623825059860, 1226105823923863564, 1154118599034601480, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_18 : checkCert 18 4 [(6, 1), (11, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_18 = true := rfl

private def c4_5_33 : Cert :=
  decode [1155527831492233276, 1225824211843743800, 1155527831492233264, 1225824211843743788, 1225824211843743784, 1225824211843743780, 1225824211843743776, 1226035455515033756,
  1228289660512436376, 627622207364138012703, 1225824623757951000, 1225824623757950996, 1228359824843278348, 1154118599034601480, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_33 : checkCert 18 4 [(7, 1), (10, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_33 = true := rfl

private def c4_5_48 : Cert :=
  decode [1225824143124463676, 1225824143124267064, 1225824143124267056, 1225824143124267052, 1225824143124267048, 1228428267697012772, 1228428267560698080, 627622207329811826723,
  1225824623690842140, 1225824623690842136, 1225824623690842132, 1226105823789645836, 1154118599034601480, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_48 : checkCert 18 4 [(8, 1), (9, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_48 = true := rfl

private def c4_5_62 : Cert :=
  decode [1153555991871619132, 1153555168043466808, 1225824074404790320, 1225824074404790316, 1225824074404790312, 1228428267697012772, 1225824623623733280, 1225824623623733276,
  1225824623623733272, 648871359367872532, 1226105823722536972, 1154118599034601480, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_62 : checkCert 18 4 [(9, 1), (8, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_62 = true := rfl

private def c4_5_75 : Cert :=
  decode [1153625536787644476, 1225824005685313592, 1225824005685313584, 1225824005685313580, 1225824554837147816, 627622207261159458859, 1225824623556624420, 1225824623556624416,
  1225824623556624412, 1225824623556952088, 1225824623556624404, 1226105823655428108, 1154118599034601480, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_75 : checkCert 18 4 [(10, 1), (7, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_75 = true := rfl

private def c4_5_89 : Cert :=
  decode [1154120729336283196, 1225823936965836856, 1225823936965836848, 1228289797949292696, 590692725432239786031, 1225824623489515560, 1225824623489515556, 1225824623489515552,
  1225824623489908764, 1225824623489515544, 1225824623489515540, 1226105823588319244, 1154118599034601480, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_89 : checkCert 18 4 [(11, 1), (6, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_89 = true := rfl

private def c4_5_103 : Cert :=
  decode [1153837469800661052, 1153837466848067640, 937875790966816816, 937875790966816812, 937875790966816808, 937875790966816804, 1225824623355297824, 1225824623355297820,
  1225824623355297816, 1226178666906583060, 1226105823454101516, 1154118599034601480, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_103 : checkCert 18 4 [(13, 1), (4, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_103 = true := rfl

private def c4_5_116 : Cert :=
  decode [1153907838544838788, 1153907835592179840, 1228289660510339224, 517121500122487720035, 1226106030486782104, 627766359043128428631, 1154118599034601552,
  520405753274567763971]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_116 : checkCert 18 4 [(14, 1), (3, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_116 = true := rfl

private def c4_5_124 : Cert :=
  decode [1153978207289016452, 1081990979042541696, 1228078624207603808, 1226106170006110292, 1154118599034601552, 556146318817867343875]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_124 : checkCert 18 4 [(15, 1), (2, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_124 = true := rfl

private def c4_5_130 : Cert :=
  decode [1154121140847837184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_130 : checkCert 18 4 [(16, 1), (1, 16), (5, 0), (12, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_5_130 = true := rfl

private def c4_5 : Cert :=
  .V 1 (.cons 1 c4_5_1 (.cons 2 c4_5_2 (.cons 3 c4_5_6 (.cons 4 c4_5_11 (.cons 6 c4_5_18 (.cons 7 c4_5_33 (.cons 8 c4_5_48 (.cons 9 c4_5_62 (.cons 10 c4_5_75 (.cons 11 c4_5_89 (.cons
  13 c4_5_103 (.cons 14 c4_5_116 (.cons 15 c4_5_124 (.cons 16 c4_5_130 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5 : checkCert 18 4 [(5, 0), (12, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c4_5 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h4_5_1 (checkedVCons h4_5_2 (checkedVCons h4_5_6 (checkedVCons h4_5_11 (checkedVCons h4_5_18 (checkedVCons h4_5_33 (checkedVCons h4_5_48 (checkedVCons h4_5_62
  (checkedVCons h4_5_75 (checkedVCons h4_5_89 (checkedVCons h4_5_103 (checkedVCons h4_5_116 (checkedVCons h4_5_124 (checkedVCons h4_5_130 (by rfl)))))))))))))))

private def c4_6_1 : Cert :=
  decode [1154118530248015872]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_1 : checkCert 18 4 [(1, 1), (16, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_1 = true := rfl

private def c4_6_2 : Cert :=
  decode [1153980403426590852, 1082060936279359616, 1082060936279359580, 1153978204738879568, 554015199375032066051]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_2 : checkCert 18 4 [(2, 1), (15, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_2 = true := rfl

private def c4_6_7 : Cert :=
  decode [1225965018051444868, 1225965018051641448, 1154118736473555024, 520583856537962813443]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_7 : checkCert 18 4 [(3, 1), (14, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_7 = true := rfl

private def c4_6_11 : Cert :=
  decode [1154121141386805308, 1153978207022678220, 1154120868522164376, 590909884683348086843, 1225894649307332656, 1225894649307332652, 1225894649307332648, 1225894649307463716,
  1225894649307332640, 1225894649307332636, 1225894649307332632, 1225894649307463700, 1226106169804783628, 1154118667485642760, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_11 : checkCert 18 4 [(4, 1), (13, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_11 = true := rfl

private def c4_6_26 : Cert :=
  decode [1225753980538519612, 1225753980538585144, 1225753980538519600, 1225753980538519596, 1225753980538585128, 1225753980538519588, 1225753980538519584, 1225753980538519580,
  1225753980538519576, 1228007981525108756, 1226106170006110220, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_26 : checkCert 18 4 [(5, 1), (12, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_26 = true := rfl

private def c4_6_39 : Cert :=
  decode [1154121004214190268, 590910024493123504191, 1154120797655204260, 1154120731150319984, 627585967667011391547, 1225753843099631664, 1225753843099631660, 1225753843099631656,
  1225753843099631652, 1225753843099631648, 1226035803407384732, 627586178567119046687, 1225754255013838872, 1225754255013838868, 1226106170006110220, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_39 : checkCert 18 4 [(7, 1), (10, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_39 = true := rfl

private def c4_6_56 : Cert :=
  decode [1225753774380286012, 1153344267969298488, 1225753774380154928, 1225753774380154924, 1225753774380154920, 1225753774380154916, 1228289660510339224, 627586178532792862755,
  1225754254946730012, 1225754254946730008, 1225754254946730004, 1226106170006110220, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_56 : checkCert 18 4 [(8, 1), (9, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_56 = true := rfl

private def c4_6_70 : Cert :=
  decode [1153555991938727996, 1153555236762878008, 1225753705660678192, 1225753705660678188, 1225753705660678184, 1228289660510339224, 590620667872628705319, 1225754254879621152,
  1225754254879621148, 1225754254879621144, 1228008255866144788, 1226106170006110220, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_70 : checkCert 18 4 [(9, 1), (8, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_70 = true := rfl

private def c4_6_84 : Cert :=
  decode [1154121004214190268, 590910024493123504191, 1153626360682840120, 1225753636941201456, 1225753636941201452, 1228428201055813788, 590656696669614114859, 1225754254812512292,
  1225754254812512288, 1225754254812512284, 1228289728894271644, 369547582679736649755, 1225754254812512276, 1226106170006110220, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_84 : checkCert 18 4 [(10, 1), (7, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_84 = true := rfl

private def c4_6_100 : Cert :=
  decode [1153767098171064380, 1153767098171064376, 1153767098171064368, 865818196996063276, 865818196996063272, 865818196996063268, 865818196996063264, 1225754254678294556,
  865887810497085464, 865887810497085460, 1226106170006110220, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_100 : checkCert 18 4 [(12, 1), (5, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_100 = true := rfl

private def c4_6_113 : Cert :=
  decode [1153837469800661052, 1153837466915176504, 937875791033925680, 937875791033925676, 937875791033925672, 937875791033925668, 937875791033925664, 1225754254611185692,
  937945404534947864, 937945404534947860, 1226106170006110220, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_113 : checkCert 18 4 [(13, 1), (4, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_113 = true := rfl

private def c4_6_126 : Cert :=
  decode [1153907838544838716, 1153907835659288632, 1009933385071788080, 1009933385071788076, 1009933385071788072, 1228428130255962148, 1009933385071788064, 1225754328367759516,
  1228289660512436376, 628740226831667433503, 1010002998572810264, 1226178666906583060, 1226106169668468748, 1010002998572810248, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_126 : checkCert 18 4 [(14, 1), (3, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_126 = true := rfl

private def c4_6_141 : Cert :=
  decode [1153978207289016452, 1081990984142815360, 1228008255463491684, 1082065745900339296, 1082065745900339292, 554017661900973680643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_141 : checkCert 18 4 [(15, 1), (2, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_141 = true := rfl

private def c4_6_147 : Cert :=
  decode [1154121140914946048]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_147 : checkCert 18 4 [(16, 1), (1, 16), (6, 0), (11, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_6_147 = true := rfl

private def c4_6 : Cert :=
  .V 1 (.cons 1 c4_6_1 (.cons 2 c4_6_2 (.cons 3 c4_6_7 (.cons 4 c4_6_11 (.cons 5 c4_6_26 (.cons 7 c4_6_39 (.cons 8 c4_6_56 (.cons 9 c4_6_70 (.cons 10 c4_6_84 (.cons 12 c4_6_100
  (.cons 13 c4_6_113 (.cons 14 c4_6_126 (.cons 15 c4_6_141 (.cons 16 c4_6_147 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6 : checkCert 18 4 [(6, 0), (11, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c4_6 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h4_6_1 (checkedVCons h4_6_2 (checkedVCons h4_6_7 (checkedVCons h4_6_11 (checkedVCons h4_6_26 (checkedVCons h4_6_39 (checkedVCons h4_6_56 (checkedVCons h4_6_70
  (checkedVCons h4_6_84 (checkedVCons h4_6_100 (checkedVCons h4_6_113 (checkedVCons h4_6_126 (checkedVCons h4_6_141 (checkedVCons h4_6_147 (by rfl)))))))))))))))

private def c4_7_1 : Cert :=
  decode [1154118875588132864]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_1 : checkCert 18 4 [(1, 1), (16, 16), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_7_1 = true := rfl

private def c4_7_2 : Cert :=
  decode [1154118876059992416, 1154118667485643044, 1156372462383794456, 1154118736473555164, 590908864542715944963]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_2 : checkCert 18 4 [(1, 2), (16, 15), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] c4_7_2 = true := rfl

private def c4_7_7 : Cert :=
  decode [1226106170006110632, 1226106170006110572, 1226106170006110560, 1226106169804783908, 627766359043128434691]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_7 : checkCert 18 4 [(1, 3), (16, 14), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c4_7_7 = true := rfl

private def c4_7_12 : Cert :=
  decode [1226105686149497328, 1226105686082388392, 1226105823856755052, 1225965361246175452, 1226035729990615192, 627803477456170526723]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_12 : checkCert 18 4 [(1, 5), (16, 12), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c4_7_12 = true := rfl

private def c4_7_18 : Cert :=
  decode [1225683886001291760, 1226178666770268384, 1228357901031112908, 1228289660510339224, 627803477456170523063, 1225683885934182824, 1225824211843875180, 1225964949332230368,
  1225683886538162412, 627550149495222175955, 1228357901031112984, 1228219223046684892, 627766111620195946703, 1226035318076407960, 1226178598185009300, 627803477456170534915]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_18 : checkCert 18 4 [(1, 6), (16, 11), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c4_7_18 = true := rfl

private def c4_7_34 : Cert :=
  decode [1225683886538162412, 627550149495222175807, 1009299517357032060, 1226105686828777772, 1225894992913105192, 1226035318076407964, 628955274090588938299, 1225683885867073588,
  1225683885934182448, 1225894992233627944, 627550149632795346991, 1225683886135509028, 1225683886202617888, 1225683543074996248, 1225824211843743764, 1225894580587855888,
  1225964949331968012, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_34 : checkCert 18 4 [(1, 7), (16, 10), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c4_7_34 = true := rfl

private def c4_7_53 : Cert :=
  decode [1081357592431296572, 1228289797882183832, 628955272991077304379, 1225683885867073588, 1228428198975439052, 1228289797949292696, 442974622882566508595, 1225683886001291308,
  1225683886135509028, 1225683886202683424, 1225683543074996248, 1225824211843743764, 1225894580587855888, 1225964949331968012, 1228428198975438856, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_53 : checkCert 18 4 [(1, 8), (16, 9), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c4_7_53 = true := rfl

private def c4_7_69 : Cert :=
  decode [1225683817952903332, 1228289660512436376, 627550149701447717507, 1225683405636043332, 1225683886001291760, 1225683543074996576, 1009932698621509912, 1225964948996423900,
  1084315209922838676, 627549974054398075323, 1225683543074996660, 1228428267560698280, 517085893537933822231, 1225964949332230364, 628955273060870535171]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_69 : checkCert 18 4 [(1, 9), (16, 8), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c4_7_69 = true := rfl

private def c4_7_84 : Cert :=
  decode [1081990983471726652, 1009651841442709924, 517085541694212933691, 1225683885867073588, 1225683885934182448, 1225683886001291308, 1225683336916566052, 1225683405636042784,
  1225683543074996248, 1225824211843743764, 1225894580588052496, 1225964949331968012, 1082060867559882760, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_84 : checkCert 18 4 [(1, 10), (16, 7), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c4_7_84 = true := rfl

private def c4_7_98 : Cert :=
  decode [1081990983471726652, 1228428267697013084, 628847221853111978043, 1225683885867073588, 1225683885934182448, 1228428267697013032, 1225683817952903340, 627550149632795349039,
  1225683336916566052, 1225683405636042784, 1225683543074996248, 1225824211843874836, 1225894580587855888, 1225964949331968012, 1082060867559882760, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_98 : checkCert 18 4 [(1, 11), (16, 6), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c4_7_98 = true := rfl

private def c4_7_114 : Cert :=
  decode [1081990983471726652, 1009933041541513636, 1228217092742906056, 517085541694212935739, 1225683885867073588, 1226035803004731548, 444452613901488490547, 1225683199477612588,
  1225683336916566052, 1225683405636042784, 1225683543074996248, 1225824211843743764, 1225894580587855888, 1225964949331968012, 1082060867559882760, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_114 : checkCert 18 4 [(1, 12), (16, 5), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c4_7_114 = true := rfl

private def c4_7_130 : Cert :=
  decode [1081990983471726652, 1153907838410621112, 590800812991360010299, 1156090781445523508, 1225683130758135856, 1155950043957168172, 1155668706419410980, 1155668637699934240,
  1153978207224004812, 1154121006296662168, 590548610278657888283, 1225824211843874836, 1153907838278500628, 1154120868721393888, 590910024390044291091, 1154120937507979448,
  590909919729207478287, 1082060867559882760, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_130 : checkCert 18 4 [(1, 14), (16, 3), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c4_7_130 = true := rfl

private def c4_7_149 : Cert :=
  decode [1153414705432887936, 1225683405636108868, 1154120729336283632, 1225683543074931124, 1153766411714822568, 1225824211843744108, 1154121141518926404, 1154121141451817188,
  590910024458763767979, 590910024182812129283]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_149 : checkCert 18 4 [(1, 15), (16, 2), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] c4_7_149 = true := rfl

private def c4_7_159 : Cert :=
  decode [1225894580588052776, 1225683817952903340, 1226035318076407964, 591702659137019058179]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_159 : checkCert 18 4 [(1, 16), (16, 1), (7, 0), (10, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_7_159 = true := rfl

private def c4_7 : Cert :=
  .C 1 (.cons 1 c4_7_1 (.cons 2 c4_7_2 (.cons 3 c4_7_7 (.cons 5 c4_7_12 (.cons 6 c4_7_18 (.cons 7 c4_7_34 (.cons 8 c4_7_53 (.cons 9 c4_7_69 (.cons 10 c4_7_84 (.cons 11 c4_7_98 (.cons
  12 c4_7_114 (.cons 14 c4_7_130 (.cons 15 c4_7_149 (.cons 16 c4_7_159 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7 : checkCert 18 4 [(7, 0), (10, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c4_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_7_1 (checkedCCons h4_7_2 (checkedCCons h4_7_7 (checkedCCons h4_7_12 (checkedCCons h4_7_18 (checkedCCons h4_7_34 (checkedCCons h4_7_53 (checkedCCons h4_7_69
  (checkedCCons h4_7_84 (checkedCCons h4_7_98 (checkedCCons h4_7_114 (checkedCCons h4_7_130 (checkedCCons h4_7_149 (checkedCCons h4_7_159 (by rfl)))))))))))))))

private def c4_8_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_1 : checkCert 18 4 [(1, 1), (16, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_1 = true := rfl

private def c4_8_2 : Cert :=
  decode [1153980406312272004, 1082060798840406144, 1226178666906583136, 1226035801261932636, 554015129006287888387]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_2 : checkCert 18 4 [(2, 1), (15, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_2 = true := rfl

private def c4_8_7 : Cert :=
  decode [1154121006361673860, 1154118736337240144, 627694302480989950111, 1225964880612491396, 1154118461392618036, 1154120937507979456, 590909920039518867587, 1225964880612491384,
  1154118736473555024, 520583786102713755651]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_7 : checkCert 18 4 [(3, 1), (14, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_7 = true := rfl

private def c4_8_17 : Cert :=
  decode [1228287530208657516, 1082060730049626208, 553691150859504718031, 1226035523764879512, 1154121141386805380, 1153485623060398208, 1225894511868379256, 1154118667485642832,
  632274183860921577475]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_17 : checkCert 18 4 [(4, 1), (13, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_17 = true := rfl

private def c4_8_26 : Cert :=
  decode [1225824143124267068, 1153485623127507000, 1153485623127506992, 1225824143124267052, 1225824143124267048, 1225824143124267044, 1225824143124267040, 1228289660512436376,
  628776009784724817951, 1225824623690842136, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_26 : checkCert 18 4 [(5, 1), (12, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_26 = true := rfl

private def c4_8_40 : Cert :=
  decode [1225753774380154940, 1153485623194615864, 1153485623194615856, 1153485623194615852, 1153485623194615848, 577587820844613668, 577587820844613664, 1226035802937622684,
  628739980987739408415, 1228289660510339224, 627766146595960129563, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_40 : checkCert 18 4 [(6, 1), (11, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_40 = true := rfl

private def c4_8_55 : Cert :=
  decode [1155738937724569660, 1226108228972052648, 1154121006296662168, 590584639110036590651, 1228357832380842140, 627513910073007015987, 1228289797949292700,
  627513910073007015983, 1226035802937622684, 627513910073007015979, 1228428201122922652, 627513910073007015975, 1227867106597931040, 1226035802937622684, 628667958578140678175,
  1228289660510339228, 627766076261609244699, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_55 : checkCert 18 4 [(7, 1), (10, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_55 = true := rfl

private def c4_8_76 : Cert :=
  decode [1153625742945878076, 1153625742945747000, 1153625742945878064, 1153625742945878060, 1226035802937622684, 590656380388222437419, 721139990985768996, 721139990985768992,
  1225965361179066592, 1082065746034557132, 628668169375202676767, 1228289660510339228, 369223710534658951195, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_76 : checkCert 18 4 [(10, 1), (7, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_76 = true := rfl

private def c4_8_93 : Cert :=
  decode [1154120729336283196, 1153696111690055736, 1153696111690055728, 1228289797949292696, 590692409185207846959, 793759985221304360, 793197585023696932, 793197585023696928,
  1226035802937622684, 628668169340775827487, 1228289660510339224, 406117198682044499995, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_93 : checkCert 18 4 [(11, 1), (6, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_93 = true := rfl

private def c4_8_109 : Cert :=
  decode [1153766480433971260, 1153766480433971256, 1153766480433971248, 865817579258970156, 865817579258970152, 865255179061624868, 865255179061362720, 1226035803407384732,
  628668169306416089119, 865255247713730584, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_109 : checkCert 18 4 [(12, 1), (5, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_109 = true := rfl

private def c4_8_123 : Cert :=
  decode [1153837469800661052, 1153836849178083384, 937875173296832560, 937875173296832556, 937875173296832552, 937312773099552804, 937312773099225120, 1228359618816704676,
  480228117490905909619, 937312841684484276, 484520091822743097375, 937312841751592984, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_123 : checkCert 18 4 [(13, 1), (4, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_123 = true := rfl

private def c4_8_139 : Cert :=
  decode [1226178666906583132, 516941461687287941543, 1153907838544838788, 1153907217922195584, 1009932767334695032, 1009932767334695028, 1009651292357984676, 1226035730464243864,
  516797663161782112355, 1226178666906583132, 1226106170006110292, 1154118944240500816, 516797663161782126595]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_139 : checkCert 18 4 [(14, 1), (3, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_139 = true := rfl

private def c4_8_152 : Cert :=
  decode [1153978207289016452, 1081990361376751744, 1226178666906583136, 1226178666906583132, 553691153504969695235]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_152 : checkCert 18 4 [(15, 1), (2, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_152 = true := rfl

private def c4_8_157 : Cert :=
  decode [1154120523177852928]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_157 : checkCert 18 4 [(16, 1), (1, 16), (8, 0), (9, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_8_157 = true := rfl

private def c4_8 : Cert :=
  .V 1 (.cons 1 c4_8_1 (.cons 2 c4_8_2 (.cons 3 c4_8_7 (.cons 4 c4_8_17 (.cons 5 c4_8_26 (.cons 6 c4_8_40 (.cons 7 c4_8_55 (.cons 10 c4_8_76 (.cons 11 c4_8_93 (.cons 12 c4_8_109
  (.cons 13 c4_8_123 (.cons 14 c4_8_139 (.cons 15 c4_8_152 (.cons 16 c4_8_157 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8 : checkCert 18 4 [(8, 0), (9, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c4_8 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h4_8_1 (checkedVCons h4_8_2 (checkedVCons h4_8_7 (checkedVCons h4_8_17 (checkedVCons h4_8_26 (checkedVCons h4_8_40 (checkedVCons h4_8_55 (checkedVCons h4_8_76
  (checkedVCons h4_8_93 (checkedVCons h4_8_109 (checkedVCons h4_8_123 (checkedVCons h4_8_139 (checkedVCons h4_8_152 (checkedVCons h4_8_157 (by rfl)))))))))))))))

private def c4_9_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_1 : checkCert 18 4 [(1, 1), (16, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_1 = true := rfl

private def c4_9_2 : Cert :=
  decode [1153980405775401092, 1082060730120929408, 1226178666906583136, 1226035801261932636, 554015093821915799555]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_2 : checkCert 18 4 [(2, 1), (15, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_2 = true := rfl

private def c4_9_7 : Cert :=
  decode [1154120591897329796, 1154120937507979444, 628848031955952863363, 1225964811893014648, 1154118736473555024, 520583750918375219203]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_7 : checkCert 18 4 [(3, 1), (14, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_7 = true := rfl

private def c4_9_13 : Cert :=
  decode [1154121141386805308, 1234910447172919488, 590909884613554866235, 1225894443149230128, 1225894443148902444, 1225894443148902440, 1225894443148902436, 1225894443149230112,
  1225894992367845404, 1225894992367845400, 1226178666906583060, 1226106169804783628, 1154118667485642760, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_13 : checkCert 18 4 [(4, 1), (13, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_13 = true := rfl

private def c4_9_27 : Cert :=
  decode [1154120591897329724, 1225824074002137600, 1225965086642995424, 1153978204336685248, 590909743018146797627, 1225824074404790320, 1225824074404790316, 1225824074404790312,
  1225824074404790308, 1225824074405052448, 1225824623623733276, 1225824623623733272, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_27 : checkCert 18 4 [(5, 1), (12, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_27 = true := rfl

private def c4_9_43 : Cert :=
  decode [1154120591897329724, 1155809237749205048, 1225753705660874800, 1225753705660874796, 1225753705660874792, 1225753705660874788, 1225753705660874784, 1225754254879817756,
  1228289660510339224, 627766146561600391195, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_43 : checkCert 18 4 [(6, 1), (11, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_43 = true := rfl

private def c4_9_57 : Cert :=
  decode [1154120591897329724, 1155809306468681784, 1225683336916697136, 1225683336916697132, 1225683336916697128, 1225683336916697124, 1225683336916697120, 1226035803407384732,
  627766111377261856799, 1226105686283845656, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_57 : checkCert 18 4 [(7, 1), (10, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_57 = true := rfl

private def c4_9_71 : Cert :=
  decode [1154120591897329724, 1153555511640522808, 1225542530708865072, 1225542530708865068, 1226035803407384732, 333556293336399087659, 1225543148580175908, 1225543148580175904,
  1226105548777783324, 1228289660510339228, 332402279981277775899, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_71 : checkCert 18 4 [(10, 1), (7, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_71 = true := rfl

private def c4_9_86 : Cert :=
  decode [1154120728799412284, 1155950181395990584, 1225542461989388336, 1228289797949292696, 590692444369579935791, 1225543148513067048, 1225543148513067044, 1225543148513067040,
  1009580992333283604, 1228428201055813784, 627766040939932422175, 1226105548710674456, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_86 : checkCert 18 4 [(11, 1), (6, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_86 = true := rfl

private def c4_9_102 : Cert :=
  decode [1154120591897329724, 1153766549153447992, 1153766549153447984, 865817647978446892, 1225543148445958184, 865325547805540388, 865325547805540384, 1226105548643565596,
  865325616457908248, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_102 : checkCert 18 4 [(12, 1), (5, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_102 = true := rfl

private def c4_9_115 : Cert :=
  decode [1153837469800661052, 1153836917897560120, 937875242016309296, 937875242016309292, 1225543148378849320, 937383141843402788, 937383141843402784, 1226105548576456732,
  1226105548576456728, 1226178666906583060, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_115 : checkCert 18 4 [(13, 1), (4, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_115 = true := rfl

private def c4_9_128 : Cert :=
  decode [1009651361077461412, 1153907838007967876, 1153907286641672320, 1009932836054171768, 1009932836054171764, 1009440804533633120, 1226178666906583132, 1226106170006110292,
  1009440804533633104, 516833691958801090563]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_128 : checkCert 18 4 [(14, 1), (3, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_128 = true := rfl

private def c4_9_138 : Cert :=
  decode [1153978206752145540, 1081990430096228480, 1226178666906583136, 1081498402933571676, 553727182301988659203]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_138 : checkCert 18 4 [(15, 1), (2, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_138 = true := rfl

private def c4_9_143 : Cert :=
  decode [1155809993141258240]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_143 : checkCert 18 4 [(16, 1), (1, 16), (9, 0), (8, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_9_143 = true := rfl

private def c4_9 : Cert :=
  .V 1 (.cons 1 c4_9_1 (.cons 2 c4_9_2 (.cons 3 c4_9_7 (.cons 4 c4_9_13 (.cons 5 c4_9_27 (.cons 6 c4_9_43 (.cons 7 c4_9_57 (.cons 10 c4_9_71 (.cons 11 c4_9_86 (.cons 12 c4_9_102
  (.cons 13 c4_9_115 (.cons 14 c4_9_128 (.cons 15 c4_9_138 (.cons 16 c4_9_143 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9 : checkCert 18 4 [(9, 0), (8, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c4_9 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h4_9_1 (checkedVCons h4_9_2 (checkedVCons h4_9_7 (checkedVCons h4_9_13 (checkedVCons h4_9_27 (checkedVCons h4_9_43 (checkedVCons h4_9_57 (checkedVCons h4_9_71
  (checkedVCons h4_9_86 (checkedVCons h4_9_102 (checkedVCons h4_9_115 (checkedVCons h4_9_128 (checkedVCons h4_9_138 (checkedVCons h4_9_143 (by rfl)))))))))))))))

private def c4_10_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_1 : checkCert 18 4 [(1, 1), (16, 16), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_10_1 = true := rfl

private def c4_10_2 : Cert :=
  decode [1154118876059992416, 1154118667485643044, 1156372741082712344, 1154118736473555164, 590908864542715944963]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_2 : checkCert 18 4 [(1, 2), (16, 15), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] c4_10_2 = true := rfl

private def c4_10_7 : Cert :=
  decode [1226106170006110632, 1226106170006110572, 1226106170006110560, 1226106169804783908, 627766359043128434691]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_7 : checkCert 18 4 [(1, 3), (16, 14), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c4_10_7 = true := rfl

private def c4_10_12 : Cert :=
  decode [721772622421361076, 1226178666837377228, 627803477456170518955, 1226105823655428460, 1009510829680427428, 1226178598187106460, 516869724016773959963, 1226178666837377448,
  1081850246654460184, 553763208865792397519, 627803477456170526723]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_12 : checkCert 18 4 [(1, 5), (16, 12), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c4_10_12 = true := rfl

private def c4_10_23 : Cert :=
  decode [1228357901031112908, 1228289660510339224, 627766005755526779379, 1228289660510339228, 1228289660510339224, 628740226969240605111, 1226178600265384092, 1226035730464243864,
  628920054226267148715, 1082065746571428044, 1228289660510339224, 627622207261159461231, 1009581542095389168, 1009651910766166440, 517121925595906707735, 1081568771610640592,
  1228357901031113200, 1228357901031113056, 1228219223046684892, 553763208865624627407, 1228289660510339652, 1226035730330026256, 627730293963333046427, 1082061279876743316,
  627803477456170534915]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_23 : checkCert 18 4 [(1, 6), (16, 11), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c4_10_23 = true := rfl

private def c4_10_48 : Cert :=
  decode [1226105961094709484, 627766005618087823423, 1228289660512436380, 516869720718406847103, 1009721798547407196, 1009511104566788440, 518023734075474319419,
  1228428267697012940, 1228289660512436376, 627766005686807302199, 865606610465522012, 1009651917208617232, 1228428267560698084, 1081709509166104780, 1081709508696342728,
  1226035803407384732, 1228289660512436376, 628955273060870535219, 937523947984126300, 627766005755560331311, 1228428269775290572, 1226035729789419684, 627766005824212701223,
  1226105617497194528, 1228289660512436376, 627586178464006277147, 1225824623556624404, 1225894992300736528, 1225965361044848652, 1082061279876743176, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_48 : checkCert 18 4 [(1, 7), (16, 10), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c4_10_48 = true := rfl

private def c4_10_79 : Cert :=
  decode [1081568771610640444, 1228289797882183832, 628955272991077304379, 937453510587777076, 865395916549849136, 721351097218170924, 721210359729815588, 1226105617497194528,
  721703008920338456, 1225824623556624404, 1225894992300736528, 1225965361044848652, 1228428198975438856, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_79 : checkCert 18 4 [(1, 8), (16, 9), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c4_10_79 = true := rfl

private def c4_10_93 : Cert :=
  decode [721351097218171372, 1225965361722228960, 628955273060870525571, 721702391183245892, 721351097218171376, 937453510184927584, 1228428063683969316, 1009511104222789912,
  1228428267560698076, 369331761775703499247, 721703008920338868, 1228357900829786532, 516869685571447949595, 1228428267426480492, 937453510587777376, 627694265201781117155,
  628955273060870535171]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_93 : checkCert 18 4 [(1, 9), (16, 8), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c4_10_93 = true := rfl

private def c4_10_110 : Cert :=
  decode [1081568698667499580, 1009510829680427428, 516869685571447949371, 937453510587777076, 865395916549849136, 721351097218170924, 721702459902722084, 721702391183245344,
  721703008920338456, 1225824005685313556, 1225894374429425680, 1225964743173537804, 1082061352819884040, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_110 : checkCert 18 4 [(1, 10), (16, 7), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c4_10_110 = true := rfl

private def c4_10_124 : Cert :=
  decode [1228287598926037052, 1228428267697013084, 628847221853111978043, 937453510587777076, 865395916549849136, 1228428267697013084, 1225472711720566956, 627442063241738457135,
  721702459902722084, 721702391183245344, 721703008920338456, 1225824005685313556, 1225894374429425680, 1225964743173537804, 1082061352215904264, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_124 : checkCert 18 4 [(1, 11), (16, 6), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c4_10_124 = true := rfl

private def c4_10_140 : Cert :=
  decode [1081990498815705148, 1009932904438104484, 1009862947876569288, 517085647247329202235, 937875310735982644, 1153766824031289692, 1225894374429950248, 1228357761243349268,
  1225964743174127840, 1081990636254658760, 1226035111918305436, 628919279240991486003, 1153625949104177196, 1153625811665223716, 1153625742945746976, 1153626360682840088,
  1225824005685313556, 1225894374429425680, 1225965086771380592, 1228219291631943880, 627693948542432317455, 1082061352819884040, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_140 : checkCert 18 4 [(1, 12), (16, 5), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c4_10_140 = true := rfl

private def c4_10_163 : Cert :=
  decode [1081990498815705148, 1153907838276403548, 590800813094439225403, 1153836986617233460, 1153766617873055792, 1153625949104177196, 1153625811665223716, 1153625742945746976,
  1153626360682840088, 1153626360615731220, 1153626360548622352, 1225965154886418728, 590909919832286693391, 1082061352215904264, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_163 : checkCert 18 4 [(1, 14), (16, 3), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c4_10_163 = true := rfl

private def c4_10_178 : Cert :=
  decode [1153766617873056168, 1225824005685313900, 1153837469800661344, 1154121141386805540, 1154120729336283632, 590909955257176950943, 590909778235804887043]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_178 : checkCert 18 4 [(1, 15), (16, 2), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] c4_10_178 = true := rfl

private def c4_10_185 : Cert :=
  decode [1153626223916679332, 590656696738333592139, 1226180865860698284, 590656696669614115259, 1153977724105588936, 1153626223982084288, 627767131483836260355]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_185 : checkCert 18 4 [(1, 16), (16, 1), (10, 0), (7, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_10_185 = true := rfl

private def c4_10 : Cert :=
  .C 1 (.cons 1 c4_10_1 (.cons 2 c4_10_2 (.cons 3 c4_10_7 (.cons 5 c4_10_12 (.cons 6 c4_10_23 (.cons 7 c4_10_48 (.cons 8 c4_10_79 (.cons 9 c4_10_93 (.cons 10 c4_10_110 (.cons 11
  c4_10_124 (.cons 12 c4_10_140 (.cons 14 c4_10_163 (.cons 15 c4_10_178 (.cons 16 c4_10_185 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10 : checkCert 18 4 [(10, 0), (7, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c4_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_10_1 (checkedCCons h4_10_2 (checkedCCons h4_10_7 (checkedCCons h4_10_12 (checkedCCons h4_10_23 (checkedCCons h4_10_48 (checkedCCons h4_10_79 (checkedCCons h4_10_93
  (checkedCCons h4_10_110 (checkedCCons h4_10_124 (checkedCCons h4_10_140 (checkedCCons h4_10_163 (checkedCCons h4_10_178 (checkedCCons h4_10_185 (by rfl)))))))))))))))

private def c4_11_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_1 : checkCert 18 4 [(1, 1), (16, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_1 = true := rfl

private def c4_11_2 : Cert :=
  decode [1153696594875449476, 1082061352148795520, 1082061279876743268, 1226178598185009248, 1226035801259835484, 554015412300183250947]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_2 : checkCert 18 4 [(2, 1), (15, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_2 = true := rfl

private def c4_11_8 : Cert :=
  decode [1225964674454061188, 1225965360977739880, 1154118736473555024, 520583680616270141443]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_8 : checkCert 18 4 [(3, 1), (14, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_8 = true := rfl

private def c4_11_12 : Cert :=
  decode [1081638929968791812, 1228428267697012836, 627657884424709607631, 1226035523564011672, 1153696732045967492, 1225894992233627752, 1154118667485642832, 632274078374477965315]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_12 : checkCert 18 4 [(4, 1), (13, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_12 = true := rfl

private def c4_11_20 : Cert :=
  decode [1153696732312305724, 1153696729359843384, 1225823936965836848, 1225823936965836844, 793760602891092008, 1225824623489515556, 1225824623489515552, 1226035455586336924,
  627622207226833274911, 1225824623489515544, 1226105823588319252, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_20 : checkCert 18 4 [(5, 1), (12, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_20 = true := rfl

private def c4_11_34 : Cert :=
  decode [1153696732312305724, 1155950043956906040, 796013917488154672, 1228289797613748380, 627549798132537624623, 1228428201055813788, 627549798132671842347, 1228428201125019804,
  627550149632661129255, 1226035803407384732, 627550149632661129251, 1226105823588319600, 1225894579917226284, 1225894992233627944, 1009581542021988628, 1228357900964004064,
  1228428269775290572, 1230191201450922184, 1226035803407384732, 1228289660512436376, 417761009029504583711, 1226178600332492956, 627766111308542380059, 1009581542021988628,
  627803477456170518551, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_34 : checkCert 18 4 [(7, 1), (10, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_34 = true := rfl

private def c4_11_62 : Cert :=
  decode [1153696732312305724, 1153696111689859128, 793759985221107760, 793759985221107756, 793759985221107752, 793759985221107748, 1228287530208657612, 627766076124203845667,
  1226035803407384732, 627766076124304508959, 1228357901031112908, 627766076124203845659, 1009581542021988628, 627803477456170518551, 1226106170006110220, 1154118876059992072,
  1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_62 : checkCert 18 4 [(8, 1), (9, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_62 = true := rfl

private def c4_11_79 : Cert :=
  decode [1153696732312305724, 1153696180409335864, 793760053940584496, 793760053940584492, 793760053940584488, 1228287530208657612, 406405147617646348327, 793267953767677984,
  1226035803407384732, 627765970639907719199, 1228357901031112908, 406153227479130572827, 793268022420045844, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_79 : checkCert 18 4 [(9, 1), (8, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_79 = true := rfl

private def c4_11_95 : Cert :=
  decode [1153696732312305724, 1153696249128812600, 793760122660061232, 793760122660061228, 1228428201055813788, 406405182801984882731, 793338322511855652, 793338322511855648,
  1226035803407384732, 627765970605547980831, 1226178600332492956, 406189256276115982363, 793338391164223508, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_95 : checkCert 18 4 [(10, 1), (7, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_95 = true := rfl

private def c4_11_111 : Cert :=
  decode [1153696732312305724, 1153696386567700536, 795733060986734640, 793479060000145452, 793479060000145448, 793479060000145444, 793479060000145440, 1226035802736296092,
  627765970536828504095, 793479128652513304, 793479128652513300, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_111 : checkCert 18 4 [(12, 1), (5, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_111 = true := rfl

private def c4_11_125 : Cert :=
  decode [1153837055338414140, 1153837055336513592, 939777880318412848, 937523879331758124, 937523879331758120, 937523879331758116, 1226035730330026140, 627765970502468765731,
  1226035729588224156, 627765970502468765727, 937523947984125976, 937523947984125972, 1226106170006110220, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_125 : checkCert 18 4 [(13, 1), (4, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_125 = true := rfl

private def c4_11_140 : Cert :=
  decode [1009581198491713956, 1226106169936904276, 1154118944039174224, 516905749552839006375, 1153907838544838788, 1153907838142185600, 1009581473369620584, 1009581542021988448,
  1156372741015603280, 520367792607500185603]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_140 : checkCert 18 4 [(14, 1), (3, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_140 = true := rfl

private def c4_11_150 : Cert :=
  decode [1153977792824672388, 1081990567535181952, 1081639140421927004, 1154118875319697488, 553799239896026587139]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_150 : checkCert 18 4 [(15, 1), (2, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_150 = true := rfl

private def c4_11_155 : Cert :=
  decode [1153696732312305664]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_155 : checkCert 18 4 [(16, 1), (1, 16), (11, 0), (6, 17), (0, 4), (17, 13)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_11_155 = true := rfl

private def c4_11 : Cert :=
  .V 1 (.cons 1 c4_11_1 (.cons 2 c4_11_2 (.cons 3 c4_11_8 (.cons 4 c4_11_12 (.cons 5 c4_11_20 (.cons 7 c4_11_34 (.cons 8 c4_11_62 (.cons 9 c4_11_79 (.cons 10 c4_11_95 (.cons 12
  c4_11_111 (.cons 13 c4_11_125 (.cons 14 c4_11_140 (.cons 15 c4_11_150 (.cons 16 c4_11_155 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11 : checkCert 18 4 [(11, 0), (6, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c4_11 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h4_11_1 (checkedVCons h4_11_2 (checkedVCons h4_11_8 (checkedVCons h4_11_12 (checkedVCons h4_11_20 (checkedVCons h4_11_34 (checkedVCons h4_11_62 (checkedVCons h4_11_79
  (checkedVCons h4_11_95 (checkedVCons h4_11_111 (checkedVCons h4_11_125 (checkedVCons h4_11_140 (checkedVCons h4_11_150 (checkedVCons h4_11_155 (by rfl)))))))))))))))

private def c4_12_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_1 : checkCert 18 4 [(1, 1), (16, 16), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_12_1 = true := rfl

private def c4_12_2 : Cert :=
  decode [1154118876059992416, 1154118667485643044, 1009651910766166296, 1154118736473555164, 590908864542715944963]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_2 : checkCert 18 4 [(1, 2), (16, 15), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] c4_12_2 = true := rfl

private def c4_12_7 : Cert :=
  decode [1226106169804783908, 1226106029547258020, 516941778349857966363, 1081709440446628044, 627766359043128432643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_7 : checkCert 18 4 [(1, 3), (16, 14), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c4_12_7 = true := rfl

private def c4_12_12 : Cert :=
  decode [1226105342619550264, 1226105686082716156, 865887810497085876, 865606610475876920, 1226178666837377232, 1226035663890088084, 443190830814524873055, 1009651910766166296,
  627803477456170526723]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_12 : checkCert 18 4 [(1, 5), (16, 12), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c4_12_12 = true := rfl

private def c4_12_21 : Cert :=
  decode [1081709504804028476, 1009651910766166072, 865607091434553396, 1228289660510339224, 443118773220520495151, 865395572885225964, 865395916415500460, 444236792928568086571,
  1226105548643762212, 1226105617363238944, 865888497088200732, 1228289660510339224, 627766146458521176091, 1225894992166518800, 1225965360910630924, 1228287530208657416, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_21 : checkCert 18 4 [(1, 6), (16, 11), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c4_12_21 = true := rfl

private def c4_12_38 : Cert :=
  decode [1083963437138380860, 1009651910839566392, 1226105342418223156, 1226105342552375340, 1226105342619549736, 1226105548643762212, 1226105617363238944, 1081709509166104780,
  1226035729655070876, 627766111274182643743, 1225754254678687768, 1225894992166518800, 1225965360910630924, 1082061279067242504, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_38 : checkCert 18 4 [(1, 7), (16, 10), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c4_12_38 = true := rfl

private def c4_12_53 : Cert :=
  decode [1228428198975438908, 1009651910839566392, 865607022782185524, 865466285293895724, 865395916549718056, 865325547805540388, 865677460178665748, 628668169306550306851,
  1225683885934510108, 865818196996063256, 865818196861845520, 1225965361722228748, 1082061279067897864, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_53 : checkCert 18 4 [(1, 8), (16, 9), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c4_12_53 = true := rfl

private def c4_12_67 : Cert :=
  decode [1081709436151660604, 1009651842113798200, 865607022782251060, 865466285293895724, 865395916549718056, 1228428267697012772, 1228428267697012768, 1225683885934510108,
  865818196996063256, 1225894992166518800, 1225964605807984652, 1228428198975438856, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_67 : checkCert 18 4 [(1, 9), (16, 8), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c4_12_67 = true := rfl

private def c4_12_80 : Cert :=
  decode [1081709436151660604, 1009651910839566392, 865607022782185524, 865466285293895724, 865817716698054824, 628523737837082773547, 865817647978446884, 865817579258970144,
  1225683130758463516, 865818196996063256, 1225894992166518800, 1225965360910630924, 1082061279067242504, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_80 : checkCert 18 4 [(1, 10), (16, 7), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c4_12_80 = true := rfl

private def c4_12_94 : Cert :=
  decode [1228287598926037052, 1009651842113798200, 865607022782185524, 1228289797949292696, 443298706133742520367, 865817716697923624, 865817647978446884, 865817579258970144,
  865818197063499804, 865818196996063256, 865818196861845520, 1225964605735174156, 1082060523891851272, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_94 : checkCert 18 4 [(1, 11), (16, 6), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c4_12_94 = true := rfl

private def c4_12_108 : Cert :=
  decode [1082063478560194620, 1009651842113798200, 865607022782185524, 865817785417400364, 865817716697923624, 865817647978446884, 865817579258970144, 1225683130758463516,
  865818196996063256, 1225894236990472208, 1225964605734584332, 1082060523891195912, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_108 : checkCert 18 4 [(1, 12), (16, 5), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c4_12_108 = true := rfl

private def c4_12_121 : Cert :=
  decode [1081990636250464316, 1153907492800102456, 1153766824031289396, 1153766686592401452, 1153766617872924712, 1153766549153447972, 1153766480433971232, 1225683130758463516,
  1153767098171064344, 1153767098036846608, 1016765417406601228, 1153767098777796616, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_121 : checkCert 18 4 [(1, 14), (16, 3), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c4_12_121 = true := rfl

private def c4_12_134 : Cert :=
  decode [1153907492799971608, 1153980406312272020, 590728755740919468035]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_134 : checkCert 18 4 [(1, 15), (16, 2), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] c4_12_134 = true := rfl

private def c4_12_137 : Cert :=
  decode [1153767101056483328]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12_137 : checkCert 18 4 [(1, 16), (16, 1), (12, 0), (5, 17), (0, 4), (17, 13)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_12_137 = true := rfl

private def c4_12 : Cert :=
  .C 1 (.cons 1 c4_12_1 (.cons 2 c4_12_2 (.cons 3 c4_12_7 (.cons 5 c4_12_12 (.cons 6 c4_12_21 (.cons 7 c4_12_38 (.cons 8 c4_12_53 (.cons 9 c4_12_67 (.cons 10 c4_12_80 (.cons 11
  c4_12_94 (.cons 12 c4_12_108 (.cons 14 c4_12_121 (.cons 15 c4_12_134 (.cons 16 c4_12_137 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_12 : checkCert 18 4 [(12, 0), (5, 17), (0, 4), (17, 13)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c4_12 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_12_1 (checkedCCons h4_12_2 (checkedCCons h4_12_7 (checkedCCons h4_12_12 (checkedCCons h4_12_21 (checkedCCons h4_12_38 (checkedCCons h4_12_53 (checkedCCons h4_12_67
  (checkedCCons h4_12_80 (checkedCCons h4_12_94 (checkedCCons h4_12_108 (checkedCCons h4_12_121 (checkedCCons h4_12_134 (checkedCCons h4_12_137 (by rfl)))))))))))))))

private def c4_13_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_1 : checkCert 18 4 [(1, 1), (16, 16), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_13_1 = true := rfl

private def c4_13_2 : Cert :=
  decode [937735054216593688, 1154118736473555164, 590908864542715940867]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_2 : checkCert 18 4 [(1, 2), (16, 15), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] c4_13_2 = true := rfl

private def c4_13_5 : Cert :=
  decode [1226105823454101868, 1226106032634265748, 481274398052849813783, 1081779877910282448, 627766359043128432643]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_5 : checkCert 18 4 [(1, 3), (16, 14), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c4_13_5 = true := rfl

private def c4_13_10 : Cert :=
  decode [1081779877910282300, 937735054216593464, 1226178666906583088, 1228359274819553324, 937453579239948328, 937383210496032804, 1226105617296195616, 1226105686015672348,
  937945404534947864, 1226178666906583060, 1225965360843522060, 1226035801259835400, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_10 : checkCert 18 4 [(1, 5), (16, 12), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c4_13_10 = true := rfl

private def c4_13_23 : Cert :=
  decode [1081779877910282300, 937735054216593464, 937594316728369200, 1228357901031112908, 1228289660510339224, 627803477456170520623, 1226178666839474348, 481130281075953633323,
  937593766972490148, 937383210428924068, 627766040871145836583, 1228357900630557092, 1226106029948272804, 480228117490805248035, 937946091125866988, 480228398656577865759,
  1228357901031112908, 1228289660510339224, 627803477456170520603, 1225824623355297812, 1225965360843522060, 1082061279876743176, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_23 : checkCert 18 4 [(1, 6), (16, 11), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c4_13_23 = true := rfl

private def c4_13_46 : Cert :=
  decode [1081779877910282300, 937734710686319012, 480120347796476790843, 1226105273765920816, 937946091327259188, 627765900202444064815, 937453166990197228, 1226180865932001448,
  627766005686807302187, 1226105548576718884, 1226105617296195616, 937735054216593684, 1226035803004731548, 627766111239822905375, 1225754254611644440, 1225824623355297812,
  1225965360843522060, 1082061279876743176, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_46 : checkCert 18 4 [(1, 7), (16, 10), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c4_13_46 = true := rfl

private def c4_13_65 : Cert :=
  decode [1081779877910282300, 937734985564225592, 937594248076001328, 937946091327259188, 1228428267627806892, 627765900202444066863, 937453510587580456, 937383141843402788,
  1227867518109812768, 1225683885867466780, 937875791033925656, 1225824623355297812, 1225965360843522060, 1082061279876743176, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_65 : checkCert 18 4 [(1, 8), (16, 9), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c4_13_65 = true := rfl

private def c4_13_80 : Cert :=
  decode [1081779804900032572, 937734985564225592, 937594248075935792, 1228287530208657612, 1228289660510339224, 480012226217927249967, 937453510587580456, 1228428267697012772,
  1228428267697012768, 1225683885867466780, 937875791033925656, 937875790966816788, 1225965360844177420, 1082061352819884040, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_80 : checkCert 18 4 [(1, 9), (16, 8), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c4_13_80 = true := rfl

private def c4_13_95 : Cert :=
  decode [1081779804900032572, 937734985564225592, 937594248075935792, 937523879331889716, 627765900202444064815, 937734985094463764, 1228428200921596060, 480192159096823091243,
  937875242016309284, 937875173296832544, 937734985564225812, 1228428200921596060, 627550149563941654559, 937875791033925656, 937875790966816788, 1225965360843522060,
  1082061352819884040, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_95 : checkCert 18 4 [(1, 10), (16, 7), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c4_13_95 = true := rfl

private def c4_13_113 : Cert :=
  decode [1081779804900032572, 1228217230181859384, 937594248075935792, 1228287598926037196, 1228289797949292696, 628955273060870524975, 937875310735786024, 937875242016309284,
  937875173296832544, 1225683062039052316, 937875791033925656, 937875790966816788, 1225965360843522060, 1082061352819884040, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_113 : checkCert 18 4 [(1, 11), (16, 6), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c4_13_113 = true := rfl

private def c4_13_128 : Cert :=
  decode [1081779877910282300, 937734985564225592, 937875448174805040, 940129380441786412, 937875310735786024, 937875242016309284, 937875173296832544, 1225683062039052316,
  937875791033925656, 937875790966816788, 1225964537015762956, 1082061352014577672, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_128 : checkCert 18 4 [(1, 12), (16, 5), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c4_13_128 = true := rfl

private def c4_13_141 : Cert :=
  decode [937875448174739880, 1153837261092225520, 480192299834210781463, 1081779877910282448, 590764784434859215075, 1081779877910282448, 1082061352014577812, 590764784537938438147]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_141 : checkCert 18 4 [(1, 14), (16, 3), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16] c4_13_141 = true := rfl

private def c4_13_149 : Cert :=
  decode [1153836849178083908, 1153837055336645104, 1153837466915176884, 1153837124055990696, 1153837466848067948, 591918694504674109443]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_149 : checkCert 18 4 [(1, 15), (16, 2), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] c4_13_149 = true := rfl

private def c4_13_155 : Cert :=
  decode [1153837469800660992]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13_155 : checkCert 18 4 [(1, 16), (16, 1), (13, 0), (4, 17), (0, 4), (17, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] c4_13_155 = true := rfl

private def c4_13 : Cert :=
  .C 1 (.cons 1 c4_13_1 (.cons 2 c4_13_2 (.cons 3 c4_13_5 (.cons 5 c4_13_10 (.cons 6 c4_13_23 (.cons 7 c4_13_46 (.cons 8 c4_13_65 (.cons 9 c4_13_80 (.cons 10 c4_13_95 (.cons 11
  c4_13_113 (.cons 12 c4_13_128 (.cons 14 c4_13_141 (.cons 15 c4_13_149 (.cons 16 c4_13_155 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_13 : checkCert 18 4 [(13, 0), (4, 17), (0, 4), (17, 13)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16] c4_13 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_13_1 (checkedCCons h4_13_2 (checkedCCons h4_13_5 (checkedCCons h4_13_10 (checkedCCons h4_13_23 (checkedCCons h4_13_46 (checkedCCons h4_13_65 (checkedCCons h4_13_80
  (checkedCCons h4_13_95 (checkedCCons h4_13_113 (checkedCCons h4_13_128 (checkedCCons h4_13_141 (checkedCCons h4_13_149 (checkedCCons h4_13_155 (by rfl)))))))))))))))

private def c5_5_1 : Cert :=
  decode [1154118598967492608]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_1 : checkCert 18 5 [(1, 1), (16, 16), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_5_1 = true := rfl

private def c5_5_2 : Cert :=
  decode [1154118598967492960, 1154118598764069156, 590908864542715940867]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_2 : checkCert 18 5 [(1, 2), (16, 15), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] c5_5_2 = true := rfl

private def c5_5_5 : Cert :=
  decode [1154118876059992344, 1082060523962499280, 1154118805058814104, 1081990979512303764, 590908722705715961859]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_5 : checkCert 18 5 [(1, 3), (16, 14), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c5_5_5 = true := rfl

private def c5_5_10 : Cert :=
  decode [868142498074397240, 868142498275723772, 868142498007288304, 1226106169936904400, 1082061279874580628, 444488959220249530667, 1011905911752820956, 627766359043128436739]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_10 : checkCert 18 5 [(1, 4), (16, 13), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c5_5_10 = true := rfl

private def c5_5_18 : Cert :=
  decode [1082060523962499132, 1226178666638148024, 517843625238546352187, 937945335144382904, 480950137091127248951, 1225824623489908780, 1225824623556952104, 868142498141505572,
  868142498208614432, 868142498275723292, 1225824623825125400, 1225824418002108432, 1010003410889670668, 1082061004998836232, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_18 : checkCert 18 5 [(1, 6), (16, 11), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c5_5_18 = true := rfl

private def c5_5_33 : Cert :=
  decode [1082061279876743228, 1010003685505434164, 1226178600265384092, 517121887150580699195, 1225824624026255592, 480228398690736278091, 937946091662606512, 627622207158180909111,
  1226106029746749608, 627622207226833274927, 1225824623556952104, 1226037860428218520, 444488959048450836519, 1226037860428218520, 444488959082810574883, 1226037860428218520,
  627622207364138010655, 1225824280563286040, 1225824418002108432, 1226037860562436248, 518095826817444218895, 1082061004927533064, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_33 : checkCert 18 5 [(1, 7), (16, 10), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c5_5_33 = true := rfl

private def c5_5_56 : Cert :=
  decode [1082060523962499132, 1228078622999380532, 1084172342132801688, 517121500122487722043, 939355735969237576, 627622207158180907063, 1226035729722048680, 627622207226833274927,
  1225824623556952104, 1228287530208657612, 448929269691448297511, 1228357761513881824, 1228289729231913116, 627622207329811828771, 1084172342132801688, 627621996464063907871,
  1225824280563286040, 1228289728961380512, 447806849910571010067, 1010003410889670668, 1082061004927533064, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_56 : checkCert 18 5 [(1, 8), (16, 9), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c5_5_56 = true := rfl

private def c5_5_78 : Cert :=
  decode [1081990155218321468, 1009933385004679224, 937875790966816820, 793760602891092012, 1225824623556952104, 1228428198975439052, 628955273060870522919, 1228428198975439052,
  628955273060870522915, 1226037860696653976, 627621996464063907871, 1225824280563286040, 1225824418002108432, 1010003410889670668, 1228428198975438856, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_78 : checkCert 18 5 [(1, 9), (16, 8), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c5_5_78 = true := rfl

private def c5_5_94 : Cert :=
  decode [1081990155218321468, 1009933385004679224, 937875790966816820, 793760602891092012, 1225824623556952104, 868141948922562596, 868142017642039328, 868142086361516060,
  868142155080992792, 1225824418002108432, 1010003410889670668, 1082061004927533064, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_94 : checkCert 18 5 [(1, 10), (16, 7), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c5_5_94 = true := rfl

private def c5_5_107 : Cert :=
  decode [1081990155218321468, 1009933385004679224, 937875790966816820, 1153696729359843372, 1225824623556952104, 1155809169029990436, 1225753774380089784, 444488713032724121635,
  1225683543074865592, 444488748217096210463, 1225824280563286040, 1225824418002108432, 1010003410889670668, 1082061004927533064, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_107 : checkCert 18 5 [(1, 11), (16, 6), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c5_5_107 = true := rfl

private def c5_5_122 : Cert :=
  decode [1081990155218321468, 1009933385004679224, 1153837466848067636, 1153696729359843372, 1155879537774168104, 1155809169029990436, 1228078418994923816, 590908581555105433635,
  1154118254831862344, 1154121074275844392, 627621996429704169651, 444488748217096212511, 1225754186696949928, 590908476036416014363, 874622753731584016, 1228289660512436376,
  520403923692352964623, 1082061004998836232, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_122 : checkCert 18 5 [(1, 13), (16, 4), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c5_5_122 = true := rfl

private def c5_5_141 : Cert :=
  decode [1155809169029991040, 1154120935494713612, 1225824486721520256, 1154118738417615056, 1154121006361673880, 590910024355684554987, 1081990155218321616, 1153978207289016828,
  591990467325468870855, 1226180865663566260, 1154121141386805544, 444488924143251624099, 1082061004998836372, 590910024355684562947]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_141 : checkCert 18 5 [(1, 14), (16, 3), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c5_5_141 = true := rfl

private def c5_5_155 : Cert :=
  decode [1155809993336556160, 1155528518359845444, 1153626360615731768, 1225824211843875324, 1153696729359843824, 1225824280563286452, 591630601400240582659]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_155 : checkCert 18 5 [(1, 15), (16, 2), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] c5_5_155 = true := rfl

private def c5_5_162 : Cert :=
  decode [1156029895385287240, 1154120316885205168, 590909602280658440195]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_162 : checkCert 18 5 [(1, 16), (16, 1), (5, 0), (12, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_5_162 = true := rfl

private def c5_5 : Cert :=
  .C 1 (.cons 1 c5_5_1 (.cons 2 c5_5_2 (.cons 3 c5_5_5 (.cons 4 c5_5_10 (.cons 6 c5_5_18 (.cons 7 c5_5_33 (.cons 8 c5_5_56 (.cons 9 c5_5_78 (.cons 10 c5_5_94 (.cons 11 c5_5_107
  (.cons 13 c5_5_122 (.cons 14 c5_5_141 (.cons 15 c5_5_155 (.cons 16 c5_5_162 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5 : checkCert 18 5 [(5, 0), (12, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] c5_5 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_5_1 (checkedCCons h5_5_2 (checkedCCons h5_5_5 (checkedCCons h5_5_10 (checkedCCons h5_5_18 (checkedCCons h5_5_33 (checkedCCons h5_5_56 (checkedCCons h5_5_78
  (checkedCCons h5_5_94 (checkedCCons h5_5_107 (checkedCCons h5_5_122 (checkedCCons h5_5_141 (checkedCCons h5_5_155 (checkedCCons h5_5_162 (by rfl)))))))))))))))

private def c5_6_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_1 : checkCert 18 5 [(1, 1), (16, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_1 = true := rfl

private def c5_6_2 : Cert :=
  decode [1153980403426590852, 1082060936208318564, 1154118876059992148, 556107334505474299907]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_2 : checkCert 18 5 [(2, 1), (15, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_2 = true := rfl

private def c5_6_6 : Cert :=
  decode [1009863016663351448, 1010003342170194052, 1154121141453914480, 591666523712202475651, 1010003342170194020, 1153907836399452240, 520367894862081566723]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_6 : checkCert 18 5 [(3, 1), (14, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_6 = true := rfl

private def c5_6_13 : Cert :=
  decode [1225894649310216252, 1225894649240355000, 591666630232726571067, 1225894649307463732, 1225894649307332652, 1225894649307332648, 1225894649307463716, 1225894649307332640,
  1225894649307332636, 1225894649307332632, 1226105892643274768, 1154118667349524492, 1154118667349327880, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_13 : checkCert 18 5 [(4, 1), (13, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_13 = true := rfl

private def c5_6_27 : Cert :=
  decode [1225753980538519612, 1225753980404367600, 1154121141518926004, 590910024148452380731, 1225753980538585140, 1225753980538519596, 1225753980538585128, 1225753980538519588,
  1225753980538519584, 1225753980538519580, 1225753980538519576, 1226105755271495696, 1154118530315124748, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_27 : checkCert 18 5 [(5, 1), (12, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_27 = true := rfl

private def c5_6_42 : Cert :=
  decode [1225753843099697212, 1154121141252587816, 590908511255114287163, 1225754048855408936, 590908511255114287159, 1225753843099631660, 1225753843099631656, 1225753843099631652,
  1225753843099631648, 1082060936208056472, 627586178567119046687, 1225754255013838872, 1226105755137343504, 1154118530315124748, 1154118529843265544, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_42 : checkCert 18 5 [(7, 1), (10, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_42 = true := rfl

private def c5_6_58 : Cert :=
  decode [1155598268955691068, 1154121141252587816, 591666313705313798203, 1225753774380154932, 1225753774380154924, 1225753774380154920, 1225753774380154916, 1226035386795557020,
  1084172342132801688, 627586178532792864803, 1225754254946730012, 1225754254946730008, 1226105755070234640, 1154118530315124748, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_58 : checkCert 18 5 [(8, 1), (9, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_58 = true := rfl

private def c5_6_74 : Cert :=
  decode [1154118804452737204, 590910024493123504191, 1153980404099776664, 590620667872628705339, 1225753705660678196, 1225753705660678188, 1225753705660678184, 1009933385072115988,
  1228428198975439052, 628955273060870524967, 1225754254879621152, 1225754254879621148, 1225754254879621144, 1228359755989649424, 1154118530315124748, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_74 : checkCert 18 5 [(9, 1), (8, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_74 = true := rfl

private def c5_6_91 : Cert :=
  decode [1154121141183381564, 1153980404099776664, 590656696669614114875, 1225753636941201460, 1225753636941201452, 1228289797951389848, 590656696669614114859, 1225754254812512292,
  1225754254812512288, 1225754254812512284, 1225754254812512280, 1226105754936016912, 1154118530315124748, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_91 : checkCert 18 5 [(10, 1), (7, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_91 = true := rfl

private def c5_6_106 : Cert :=
  decode [1153767098171064380, 1153767098171064376, 1153767098171064372, 865818196996063276, 865818196996063272, 865818196996063268, 1225754254678294560, 1228289660176892056,
  628740226900386908191, 1225754254678294552, 1226105754801799184, 1154118530315124748, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_106 : checkCert 18 5 [(12, 1), (5, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_106 = true := rfl

private def c5_6_120 : Cert :=
  decode [1153837469800661052, 1153837466915176504, 1153837466915176500, 937875791033925676, 937875791033925672, 937875791033925668, 937945403930968576, 1228287530005233868,
  627586178361161945123, 1225754254611185692, 1225754254611185688, 1226105754734690320, 1154118529440940044, 1154118530315124744, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_120 : checkCert 18 5 [(13, 1), (4, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_120 = true := rfl

private def c5_6_135 : Cert :=
  decode [1153907838544838716, 1153907838544838712, 1009933385071788084, 1009933385071788076, 1009933385071788072, 1228428130255962148, 1010002998035939912, 1081850242292383948,
  627586178326835761187, 1082061279876743320, 628740226831667431455, 1225754255148056944, 1228289729231913112, 627803477456170520603, 1226106170006110224, 1154118530315124748,
  1010002998572810248, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_135 : checkCert 18 5 [(14, 1), (3, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_135 = true := rfl

private def c5_6_153 : Cert :=
  decode [1154121141588131968, 1154118530044592212, 627586073188217393451, 1153978204403335300, 1081990979109650560, 1081990979109650556, 1228008255463491688, 1228008255463491684,
  1228008255463491680, 554015023453171628035]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_153 : checkCert 18 5 [(15, 1), (2, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_153 = true := rfl

private def c5_6_163 : Cert :=
  decode [1225753842092999168, 1153978206550819020, 1225754185690382512, 590909637465030531075]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_163 : checkCert 18 5 [(16, 1), (1, 16), (6, 0), (11, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_6_163 = true := rfl

private def c5_6 : Cert :=
  .V 1 (.cons 1 c5_6_1 (.cons 2 c5_6_2 (.cons 3 c5_6_6 (.cons 4 c5_6_13 (.cons 5 c5_6_27 (.cons 7 c5_6_42 (.cons 8 c5_6_58 (.cons 9 c5_6_74 (.cons 10 c5_6_91 (.cons 12 c5_6_106
  (.cons 13 c5_6_120 (.cons 14 c5_6_135 (.cons 15 c5_6_153 (.cons 16 c5_6_163 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6 : checkCert 18 5 [(6, 0), (11, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] c5_6 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h5_6_1 (checkedVCons h5_6_2 (checkedVCons h5_6_6 (checkedVCons h5_6_13 (checkedVCons h5_6_27 (checkedVCons h5_6_42 (checkedVCons h5_6_58 (checkedVCons h5_6_74
  (checkedVCons h5_6_91 (checkedVCons h5_6_106 (checkedVCons h5_6_120 (checkedVCons h5_6_135 (checkedVCons h5_6_153 (checkedVCons h5_6_163 (by rfl)))))))))))))))

private def c5_7_1 : Cert :=
  decode [1154118461528539136]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_1 : checkCert 18 5 [(1, 1), (16, 16), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_7_1 = true := rfl

private def c5_7_2 : Cert :=
  decode [1154118461595648424, 1154118461595648364, 1154118461595648352, 1153907835927593180, 590908652336971784195]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_2 : checkCert 18 5 [(1, 2), (16, 15), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] c5_7_2 = true := rfl

private def c5_7_7 : Cert :=
  decode [1154118876059992560, 1154118876059992500, 1154118876059992488, 1154118460721529184, 1154118667282415908, 1154118736406446300, 590908864542715949059]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_7 : checkCert 18 5 [(1, 3), (16, 14), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c5_7_7 = true := rfl

private def c5_7_14 : Cert :=
  decode [1226105686149497328, 1226105686082388392, 1226105823856755052, 1010003685364924636, 1082061279403114648, 627766359043128436739]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_14 : checkCert 18 5 [(1, 4), (16, 13), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c5_7_14 = true := rfl

private def c5_7_20 : Cert :=
  decode [1227937886719379516, 1226178666837377184, 517121887150580697147, 1225683885867073588, 1225683885934182448, 1227937886987814956, 1225683886135509028, 1225683886202617888,
  1227937544061519896, 1225824211843874836, 1225894580588052496, 1010003273450979340, 1082060867488907272, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_20 : checkCert 18 5 [(1, 6), (16, 11), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c5_7_20 = true := rfl

private def c5_7_34 : Cert :=
  decode [1227937886719379516, 1226035318076407964, 517121887150580697147, 1225683885867073588, 1082061279742525592, 628704198103401498675, 1225683886001291308, 1225683886135509028,
  1225683886202617888, 1225683543074930712, 1225824211843743764, 1225894580587855888, 1010003273450717196, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_34 : checkCert 18 5 [(1, 7), (16, 10), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c5_7_34 = true := rfl

private def c5_7_49 : Cert :=
  decode [1227937886719379516, 1225683885799965112, 1084172342132801688, 628919173895107383355, 1225683543074996664, 937875104583581972, 627550149564142981175, 1225683885934182448,
  1225683886001291308, 1225683886135509028, 1226035318076407964, 627550149735773898787, 1225683543074930712, 1225824211843743764, 1225894580587855888, 1010003273450717196,
  1082060867488907272, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_49 : checkCert 18 5 [(1, 8), (16, 9), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c5_7_49 = true := rfl

private def c5_7_67 : Cert :=
  decode [1083611593417295932, 1228287392767606988, 517085893537933822011, 1225683885867073588, 1225683885934182448, 1225683886001291308, 1226035318076407968, 1228289660512436376,
  627550149701447716903, 1225683405636042784, 1225683543074930712, 1225824211843743764, 1225894580587855888, 1010003273450979340, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_67 : checkCert 18 5 [(1, 9), (16, 8), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c5_7_67 = true := rfl

private def c5_7_83 : Cert :=
  decode [1084244293639604284, 1009933385814114504, 517085893537933822011, 1225683885867073588, 1225683885934182448, 1225683886001291308, 1225683336916566052, 1225683405636042784,
  1225683543074930712, 1225824211843743764, 1225894580588052496, 1010003273450717196, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_83 : checkCert 18 5 [(1, 10), (16, 7), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c5_7_83 = true := rfl

private def c5_7_97 : Cert :=
  decode [1084244293639604284, 1228428267627806916, 517085893537933822011, 1225683885867073588, 1225683885934182448, 1225683886001094952, 627550149632795346991, 1225683336916566052,
  1225683405636042784, 1225683543074930712, 1225824211843874836, 1225894580587855888, 1010003273450717196, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_97 : checkCert 18 5 [(1, 11), (16, 6), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c5_7_97 = true := rfl

private def c5_7_112 : Cert :=
  decode [1225683885732855868, 1009933387823120572, 517085893537933822011, 1153837332227489944, 481346102048907593783, 1225683130758135856, 1225683199477612588, 1225683336916566052,
  1225683405636042784, 1225683543074930964, 1225683543007822000, 628704022559498178587, 1225824211843874836, 1225894580588052496, 1010003273450979340, 1082060867488907272, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_112 : checkCert 18 5 [(1, 13), (16, 4), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c5_7_112 = true := rfl

private def c5_7_129 : Cert :=
  decode [1154121141588132476, 590910024182812117055, 1153907838544838712, 1156090781445130292, 1153766961470308536, 590910024182812117043, 1153980403493699736,
  591846422505935865903, 1153980403493699736, 591702377686738405415, 1154121141453914336, 591702342502332762147, 1225683543074799912, 1154121141185478840, 590910024182812119067,
  1153837469800661340, 1153978204470444236, 1154121140982055092, 628776044969164019735, 1225894580252311992, 1154121141185478840, 590910024182812119059, 1154118738484723896,
  517121676044348164111, 1155669255168591880, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_129 : checkCert 18 5 [(1, 14), (16, 3), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c5_7_129 = true := rfl

private def c5_7_155 : Cert :=
  decode [1153977517881753660, 1153907837873750072, 1153837469129572404, 1156020412701018160, 1155950043956906028, 1155668706419410980, 1155668637699868704, 1225683543074930712,
  1225824211843743764, 1154123203107487924, 590909672649402615827, 1010003273450717196, 1153979716905009160, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_155 : checkCert 18 5 [(1, 15), (16, 2), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] c5_7_155 = true := rfl

private def c5_7_169 : Cert :=
  decode [1225894580588052776, 1225683817952903336, 1153980337458577560, 591702659137019058179]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_169 : checkCert 18 5 [(1, 16), (16, 1), (7, 0), (10, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_7_169 = true := rfl

private def c5_7 : Cert :=
  .C 1 (.cons 1 c5_7_1 (.cons 2 c5_7_2 (.cons 3 c5_7_7 (.cons 4 c5_7_14 (.cons 6 c5_7_20 (.cons 7 c5_7_34 (.cons 8 c5_7_49 (.cons 9 c5_7_67 (.cons 10 c5_7_83 (.cons 11 c5_7_97 (.cons
  13 c5_7_112 (.cons 14 c5_7_129 (.cons 15 c5_7_155 (.cons 16 c5_7_169 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7 : checkCert 18 5 [(7, 0), (10, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] c5_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_7_1 (checkedCCons h5_7_2 (checkedCCons h5_7_7 (checkedCCons h5_7_14 (checkedCCons h5_7_20 (checkedCCons h5_7_34 (checkedCCons h5_7_49 (checkedCCons h5_7_67
  (checkedCCons h5_7_83 (checkedCCons h5_7_97 (checkedCCons h5_7_112 (checkedCCons h5_7_129 (checkedCCons h5_7_155 (checkedCCons h5_7_169 (by rfl)))))))))))))))

private def c5_8_1 : Cert :=
  decode [1154118875521024000]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_1 : checkCert 18 5 [(1, 1), (16, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_1 = true := rfl

private def c5_8_2 : Cert :=
  decode [1153980403560808580, 1082060798840406144, 1082060798840406140, 1082060798769102952, 1082061279335678048, 1081990979852042324, 554015129006287892483]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_2 : checkCert 18 5 [(2, 1), (15, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_2 = true := rfl

private def c5_8_9 : Cert :=
  decode [1009863016529264792, 1010003204731240580, 1010003204603314596, 517121640822562883715, 1010003204731568252, 1010003204731240564, 1154118736406446164, 1153907836332343376,
  520583786102713759747]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_9 : checkCert 18 5 [(3, 1), (14, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_9 = true := rfl

private def c5_8_18 : Cert :=
  decode [1153485623060398140, 1153485623060398136, 1225894511868641332, 1225894511868641324, 1225894511868379176, 1225894511868379172, 1225894511868379168, 1225894511868641308,
  1225894992434954264, 1226106170006110224, 1154118944240500748, 1154118667686969352, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_18 : checkCert 18 5 [(4, 1), (13, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_18 = true := rfl

private def c5_8_31 : Cert :=
  decode [1225824143124267068, 1153485623127507000, 1153485623127506996, 1225824143124267052, 1225824143124267048, 1225824143124267044, 1225824143124267040, 1225824143124463644,
  1225824623690842136, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_31 : checkCert 18 5 [(5, 1), (12, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_31 = true := rfl

private def c5_8_44 : Cert :=
  decode [1225753774380154940, 1153485623194615864, 1225753774380286004, 1225753774380154924, 1225753774380154920, 1225753774380154916, 1225753774380154912, 1225753774380285980,
  1226105755070234648, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_44 : checkCert 18 5 [(6, 1), (11, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_44 = true := rfl

private def c5_8_57 : Cert :=
  decode [1225613105611341884, 1153485623261724728, 1225613105611407412, 1225613105611407404, 1225613105611407400, 1225613105611407396, 1225613105611407392, 1226178600265384088,
  295760957919482349599, 1226105617698521112, 1226106170006110224, 1154118875521024012, 1154118875588132872, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_57 : checkCert 18 5 [(7, 1), (10, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_57 = true := rfl

private def c5_8_71 : Cert :=
  decode [1154121141183381564, 1153625742945878072, 1225612899452977204, 1225612899452977196, 1228289797951389848, 590656380388222437419, 1225613517324288036, 1225613517324288032,
  1225613517324288028, 1226105617497194520, 1226106170006110224, 1154118875521024012, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_71 : checkCert 18 5 [(10, 1), (7, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_71 = true := rfl

private def c5_8_85 : Cert :=
  decode [1153696111689859132, 1153696111690055736, 1153696111689859124, 1153696111689859116, 793759985221107752, 1225613517257179172, 1225613517257179168, 793197653675868188,
  793197653675868184, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_85 : checkCert 18 5 [(11, 1), (6, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_85 = true := rfl

private def c5_8_98 : Cert :=
  decode [1153766480433971260, 1153766480433971256, 1153766480433971252, 865817579258970156, 865817579258970152, 1225613517190070308, 1225613517190070304, 865255247713730588,
  865255247713730584, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_98 : checkCert 18 5 [(12, 1), (5, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_98 = true := rfl

private def c5_8_111 : Cert :=
  decode [1153837469800661052, 1153836849178083384, 1153836849178083380, 937875173296832556, 937875173296832552, 937312773099552804, 937312773099552800, 937312841751592988,
  937312841751592984, 1226106170006110224, 1154118944240500748, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_111 : checkCert 18 5 [(13, 1), (4, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_111 = true := rfl

private def c5_8_124 : Cert :=
  decode [1153907838544838716, 1153907838544838712, 1009932767334694964, 1009932767334694956, 1009932767334694952, 1009370367137480740, 1009370367137480736, 1009370435789455388,
  1009862398059937992, 517951711665808476187, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_124 : checkCert 18 5 [(14, 1), (3, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_124 = true := rfl

private def c5_8_138 : Cert :=
  decode [1153978204537553028, 1081990361376751744, 1081990361376751740, 1081428029898621032, 1081428029898621028, 1226106170006110296, 553691151308093927427]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_138 : checkCert 18 5 [(15, 1), (2, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_138 = true := rfl

private def c5_8_145 : Cert :=
  decode [1153485488575807640, 592062920476230420483]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_145 : checkCert 18 5 [(16, 1), (1, 16), (8, 0), (9, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_8_145 = true := rfl

private def c5_8 : Cert :=
  .V 1 (.cons 1 c5_8_1 (.cons 2 c5_8_2 (.cons 3 c5_8_9 (.cons 4 c5_8_18 (.cons 5 c5_8_31 (.cons 6 c5_8_44 (.cons 7 c5_8_57 (.cons 10 c5_8_71 (.cons 11 c5_8_85 (.cons 12 c5_8_98
  (.cons 13 c5_8_111 (.cons 14 c5_8_124 (.cons 15 c5_8_138 (.cons 16 c5_8_145 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8 : checkCert 18 5 [(8, 0), (9, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] c5_8 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h5_8_1 (checkedVCons h5_8_2 (checkedVCons h5_8_9 (checkedVCons h5_8_18 (checkedVCons h5_8_31 (checkedVCons h5_8_44 (checkedVCons h5_8_57 (checkedVCons h5_8_71
  (checkedVCons h5_8_85 (checkedVCons h5_8_98 (checkedVCons h5_8_111 (checkedVCons h5_8_124 (checkedVCons h5_8_138 (checkedVCons h5_8_145 (by rfl)))))))))))))))

private def c5_9_1 : Cert :=
  decode [1154118875453915136]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_1 : checkCert 18 5 [(1, 1), (16, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_1 = true := rfl

private def c5_9_2 : Cert :=
  decode [1082060730120929408, 1082060730120929404, 1082060730049626228, 1154118876059992148, 556323190561767956483]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_2 : checkCert 18 5 [(2, 1), (15, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_2 = true := rfl

private def c5_9_7 : Cert :=
  decode [1009863016462221464, 1010003136011763844, 1010003410761744752, 590910024251531593859, 1010003136012157052, 1010003136012157044, 1153907836332343376, 520583750918375223299]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_7 : checkCert 18 5 [(3, 1), (14, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_7 = true := rfl

private def c5_9_15 : Cert :=
  decode [1154121141518926004, 590910024493123504191, 1154121141116272696, 1154120935228375312, 1225894854928892132, 627657954892238032951, 1225894443148902444, 1225894443148902440,
  1225894443148902436, 1225894443149230112, 1225894992367845404, 1225894992367845400, 1226106170006110224, 1154118667148197900, 1154118667686969352, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_15 : checkCert 18 5 [(4, 1), (13, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_15 = true := rfl

private def c5_9_31 : Cert :=
  decode [1225824074404790332, 1153555991871619128, 1153555991871619124, 1225824074404790316, 1225824074404790312, 1225824074404790308, 649645414815367200, 1225824623623733276,
  1225824623623733272, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_31 : checkCert 18 5 [(5, 1), (12, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_31 = true := rfl

private def c5_9_44 : Cert :=
  decode [1225753705660678204, 1153555991938727992, 1153555991938727988, 1225753705660678188, 1225753705660678184, 1225753705660678180, 649645414882476064, 1225754254879621148,
  1226105755003125784, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_44 : checkCert 18 5 [(6, 1), (11, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_44 = true := rfl

private def c5_9_57 : Cert :=
  decode [1153555992005836860, 1154121141116272696, 1153555992005836852, 1153555992005836844, 649645414949584936, 649645414949584932, 649645414949584928, 1226178600265384088,
  627766111377261856799, 1226105686283845656, 1226106170006110224, 1154118876059992076, 1154118875588132872, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_57 : checkCert 18 5 [(7, 1), (10, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_57 = true := rfl

private def c5_9_71 : Cert :=
  decode [1154121141183381564, 1154121141116272696, 1153555511640588340, 1153555511640588332, 1228428198977536204, 627478092073083602987, 649223134436130852, 649223134436130848,
  649223203088498716, 1226105548777783320, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_71 : checkCert 18 5 [(10, 1), (7, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_71 = true := rfl

private def c5_9_85 : Cert :=
  decode [1153696180409335868, 1153696180409466936, 1153696180409335860, 1153696180409335852, 793267953767809064, 793267953767677988, 793267953767809056, 793268022420045852,
  793268022420045848, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_85 : checkCert 18 5 [(11, 1), (6, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_85 = true := rfl

private def c5_9_98 : Cert :=
  decode [1153766549153447996, 1153766549153447992, 1153766549153447988, 865817647978446892, 865325547805737000, 865325547805540388, 865325547805736992, 865325616457908252,
  865325616457908248, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_98 : checkCert 18 5 [(12, 1), (5, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_98 = true := rfl

private def c5_9_111 : Cert :=
  decode [1153837469800661052, 1154121141116272696, 1153836917897560116, 937875242016309292, 937383141843664936, 937383141843402788, 937383141843664928, 937383210495770652,
  1226105548576456728, 1226106170006110224, 1154118323282706444, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_111 : checkCert 18 5 [(13, 1), (4, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_111 = true := rfl

private def c5_9_124 : Cert :=
  decode [1153907838544838716, 1153907838544838712, 1009932836054171700, 1009932836054171692, 1009440735881592872, 1009440735881265188, 1009440735881592864, 1009440804533960732,
  1009440804533633048, 1226106170006110224, 1154118876059992076, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_124 : checkCert 18 5 [(14, 1), (3, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_124 = true := rfl

private def c5_9_137 : Cert :=
  decode [1153977655385718844, 1081990430096228408, 1081990430096228404, 1081990430096228396, 1081498329919520808, 1081498329923321892, 1081498329919520800, 1081498329923321884,
  1081498329923321880, 1081498398571888656, 1083752401772611596, 1154118324020379656, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_137 : checkCert 18 5 [(15, 1), (2, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_137 = true := rfl

private def c5_9_150 : Cert :=
  decode [1155809993141258240]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_150 : checkCert 18 5 [(16, 1), (1, 16), (9, 0), (8, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_9_150 = true := rfl

private def c5_9 : Cert :=
  .V 1 (.cons 1 c5_9_1 (.cons 2 c5_9_2 (.cons 3 c5_9_7 (.cons 4 c5_9_15 (.cons 5 c5_9_31 (.cons 6 c5_9_44 (.cons 7 c5_9_57 (.cons 10 c5_9_71 (.cons 11 c5_9_85 (.cons 12 c5_9_98
  (.cons 13 c5_9_111 (.cons 14 c5_9_124 (.cons 15 c5_9_137 (.cons 16 c5_9_150 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9 : checkCert 18 5 [(9, 0), (8, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] c5_9 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h5_9_1 (checkedVCons h5_9_2 (checkedVCons h5_9_7 (checkedVCons h5_9_15 (checkedVCons h5_9_31 (checkedVCons h5_9_44 (checkedVCons h5_9_57 (checkedVCons h5_9_71
  (checkedVCons h5_9_85 (checkedVCons h5_9_98 (checkedVCons h5_9_111 (checkedVCons h5_9_124 (checkedVCons h5_9_137 (checkedVCons h5_9_150 (by rfl)))))))))))))))

private def c5_10_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_1 : checkCert 18 5 [(1, 1), (16, 16), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_10_1 = true := rfl

private def c5_10_2 : Cert :=
  decode [1154118876059992488, 1154118876059992428, 1154118667080892708, 1154118875386806552, 590908864542715944963]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_2 : checkCert 18 5 [(1, 2), (16, 15), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] c5_10_2 = true := rfl

private def c5_10_7 : Cert :=
  decode [1154118876059992560, 1154118876059992500, 1154118876059992428, 937453166990197228, 1226106103364976812, 590908899382416904547, 1154118667081089316, 1154118875923677356,
  590908864198044813595, 590908864542715949059]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_7 : checkCert 18 5 [(1, 3), (16, 14), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c5_10_7 = true := rfl

private def c5_10_17 : Cert :=
  decode [1226105754936017332, 865395985202217384, 1226105823655428460, 1009511173278073112, 1226106169936904688, 1225965361581588700, 553763208865792397519, 627766359043128436739]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_17 : checkCert 18 5 [(1, 4), (16, 13), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c5_10_17 = true := rfl

private def c5_10_25 : Cert :=
  decode [1081568767315673148, 1226035729521049760, 516869685571447949371, 937453579239948340, 1082063412258734232, 628920054226267146291, 721351165870473260, 1226035730327863452,
  369259739331711469607, 1226035730327863452, 627766076158563584035, 1226105754936016920, 1225824623556624404, 1225894992300736528, 1010003685163597836, 1082061279201460232, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_25 : checkCert 18 5 [(1, 6), (16, 11), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c5_10_25 = true := rfl

private def c5_10_42 : Cert :=
  decode [1081568767315673148, 1226035730265800860, 516869685571447949371, 937453579240144948, 865395985202085936, 721351165870473260, 721210428382183460, 721140059638005792,
  1225754254812512280, 1225824623556624404, 1225894992300736528, 1010003685163597836, 1082061279201460232, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_42 : checkCert 18 5 [(1, 7), (16, 10), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c5_10_42 = true := rfl

private def c5_10_56 : Cert :=
  decode [1083822699650156604, 1009511104625705016, 937453510587777076, 865395916549849136, 721351097218170924, 721210359729815588, 1226035729788960924, 627766076158563584035,
  1225754254812512280, 1225824623556624404, 1225894992300736528, 1010003685163597836, 1082061279201460232, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_56 : checkCert 18 5 [(1, 8), (16, 9), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c5_10_56 = true := rfl

private def c5_10_70 : Cert :=
  decode [1081568698663632956, 1009511104625705016, 937453510587580468, 865395916549718064, 721351097218105388, 1226035729788960924, 369511659470227245095, 721702391183245344,
  721703008920338456, 721703008853229588, 721703008786120720, 1012257068278810636, 1084314662317197320, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_70 : checkCert 18 5 [(1, 9), (16, 8), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c5_10_70 = true := rfl

private def c5_10_84 : Cert :=
  decode [1081568698663305276, 1009511104625705016, 937453510587580468, 865395916549718064, 721351097218105388, 721702459902722084, 721702391183245344, 1225753636941201432,
  1225824005685313556, 1225894374429425680, 1010003067292286988, 1082060661330149384, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_84 : checkCert 18 5 [(1, 10), (16, 7), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c5_10_84 = true := rfl

private def c5_10_97 : Cert :=
  decode [1081568698663632956, 1009511104625705016, 937453510587777076, 865395916549849136, 723605098204694572, 721702459902722084, 721702391183245344, 1225753636941201432,
  1225824005685313556, 1225894374429425680, 1010003067292286988, 1084315141205459220, 554015058637543704587, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_97 : checkCert 18 5 [(1, 11), (16, 6), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c5_10_97 = true := rfl

private def c5_10_111 : Cert :=
  decode [1081990498811510844, 1009932904773910584, 1153836986617036852, 1153766617872924720, 1153625949104111660, 1153625811665223716, 1153625742945746976, 1153626360682840088,
  1153626360615731220, 1153626360548622352, 1154121141518926012, 517121570491231897615, 1153626360414404616, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_111 : checkCert 18 5 [(1, 13), (16, 4), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c5_10_111 = true := rfl

private def c5_10_125 : Cert :=
  decode [1081990498811510844, 1012186905760434232, 1153836986617036852, 1153766617872924720, 1153625949104177196, 1153625811665223716, 1153625742945746976, 1153626360682840088,
  1153626360615731220, 1153626360548622352, 1154121141518926008, 517121570491231897615, 1153626361355632936, 590837968031883200523, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_125 : checkCert 18 5 [(1, 14), (16, 3), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c5_10_125 = true := rfl

private def c5_10_140 : Cert :=
  decode [1153625949104112112, 1153626360682840500, 1153766617872925096, 1225824005685313900, 1153766617874760104, 1153626363366801636, 591810745483951870135, 1153980337458577556,
  591810745318595637251]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_140 : checkCert 18 5 [(1, 15), (16, 2), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] c5_10_140 = true := rfl

private def c5_10_149 : Cert :=
  decode [1153626363436007580, 591810716965369022467]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_149 : checkCert 18 5 [(1, 16), (16, 1), (10, 0), (7, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_10_149 = true := rfl

private def c5_10 : Cert :=
  .C 1 (.cons 1 c5_10_1 (.cons 2 c5_10_2 (.cons 3 c5_10_7 (.cons 4 c5_10_17 (.cons 6 c5_10_25 (.cons 7 c5_10_42 (.cons 8 c5_10_56 (.cons 9 c5_10_70 (.cons 10 c5_10_84 (.cons 11
  c5_10_97 (.cons 13 c5_10_111 (.cons 14 c5_10_125 (.cons 15 c5_10_140 (.cons 16 c5_10_149 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10 : checkCert 18 5 [(10, 0), (7, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] c5_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_10_1 (checkedCCons h5_10_2 (checkedCCons h5_10_7 (checkedCCons h5_10_17 (checkedCCons h5_10_25 (checkedCCons h5_10_42 (checkedCCons h5_10_56 (checkedCCons h5_10_70
  (checkedCCons h5_10_84 (checkedCCons h5_10_97 (checkedCCons h5_10_111 (checkedCCons h5_10_125 (checkedCCons h5_10_140 (checkedCCons h5_10_149 (by rfl)))))))))))))))

private def c5_11_1 : Cert :=
  decode [1154118875319697408]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_1 : checkCert 18 5 [(1, 1), (16, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_1 = true := rfl

private def c5_11_2 : Cert :=
  decode [1153980404099776644, 1082061279134351460, 1154118876059992148, 556323120259662878723]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_2 : checkCert 18 5 [(2, 1), (15, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_2 = true := rfl

private def c5_11_6 : Cert :=
  decode [1014371018301182104, 1010002998572810372, 1154121141453914480, 591846667697297295491, 1010003685096489060, 1153907836332343376, 520583680616270145539]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_6 : checkCert 18 5 [(3, 1), (14, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_6 = true := rfl

private def c5_11_13 : Cert :=
  decode [1153907424080494720, 1225894992233627748, 1154118667013980244, 484844240972877404439, 1226178666906583136, 627658165654873180387, 1226035730191548524,
  482536143962677184719, 1086287874850754712, 1153696732312305796, 1225894992233627748, 1154118667013980244, 1154118667686969424, 484844240972877414403]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_13 : checkCert 18 5 [(4, 1), (13, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_13 = true := rfl

private def c5_11_27 : Cert :=
  decode [1153696732312305724, 1153696732312305720, 1155950730346367028, 1225823936965836844, 1082061004927533208, 627621855726709770283, 1225824623489515556, 1225824623489515552,
  1225824623489515548, 796084148726269976, 1226105823588319248, 1154118598294568972, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_27 : checkCert 18 5 [(5, 1), (12, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_27 = true := rfl

private def c5_11_41 : Cert :=
  decode [1153696732312305724, 1153696732312305720, 1155950043956906036, 796013917488154668, 793549428073300316, 406405428749092784171, 1228428201055813784, 627550149632661129255,
  1082060867559882904, 627550149632661129251, 1082061279402786968, 627766111308542380063, 1226178666906583388, 406441422361739659291, 1009581542021988628, 627766359043128428563,
  1154118944643154124, 590908864542715938831, 1154118875588132872, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_41 : checkCert 18 5 [(7, 1), (10, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_41 = true := rfl

private def c5_11_61 : Cert :=
  decode [1153696732312305724, 1153696732312305720, 1155950112676382772, 796013986207631404, 1228289797951389848, 627513769335652878379, 1226037860696653976, 627513769335652878375,
  1228287530208657612, 1226035729722245276, 627766076124203847715, 1082061279876743320, 627766076124304508959, 1081922741342371992, 627766076124304508955, 1009581542022381844,
  627766359043128428563, 1154118944240500940, 590908864542715938831, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_61 : checkCert 18 5 [(8, 1), (9, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_61 = true := rfl

private def c5_11_82 : Cert :=
  decode [1153696732312305724, 1153696732312305720, 1155950181395859508, 796014054927108140, 1228289797951389848, 627405753313340164139, 1225965361111957728, 1228428198975439052,
  628955273060870524967, 1228289660510339224, 627765970639907719203, 1082061279876743320, 627765970639907719199, 1081922741342371992, 627765970639907719195, 1009581542021988628,
  627766359043128428563, 1082060798840406220, 590908864542715938831, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_82 : checkCert 18 5 [(9, 1), (8, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_82 = true := rfl

private def c5_11_103 : Cert :=
  decode [1153696729695060028, 1153696732312305720, 1155950250115336244, 796014123646584876, 1228289797951389848, 406405182801984882731, 1226037860696653976, 406189221126103631911,
  793830491336999260, 627765970605514426403, 1082061279876743320, 406189256276115982367, 1081922741342371992, 406189256276115982363, 1009581542021988628, 627766359043128428563,
  1154118944643154124, 590908864542715938831, 1154118876059992072, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_103 : checkCert 18 5 [(10, 1), (7, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_103 = true := rfl

private def c5_11_123 : Cert :=
  decode [1153696732312305724, 1153696732312305720, 1153696386567700532, 793479060000145452, 793479060000145448, 793479060000145444, 1082061214709842072, 627765970536828504099,
  1226106029747142824, 407415362375186909215, 793479128652513304, 1009581198491713812, 627766359043128428563, 1154118944643154124, 590908864542715938831, 1154118876059992072,
  1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_123 : checkCert 18 5 [(12, 1), (5, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_123 = true := rfl

private def c5_11_140 : Cert :=
  decode [1153837055336316988, 1156091056323037240, 940129380441917492, 939777880318412844, 1084312873462726808, 481166274723027355691, 1226037860696653976, 627406034376000014375,
  937523466947920436, 1084172341929377944, 627765970502535876643, 1082061279876743320, 627765970502468765727, 1082061279876743320, 627765970502468765723, 1226035730327863448,
  627765970502468765715, 1154118805058814104, 590908511152068626447, 1154118185843884040, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_140 : checkCert 18 5 [(13, 1), (4, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_140 = true := rfl

private def c5_11_161 : Cert :=
  decode [1232656926474180904, 1153907424080494720, 1226178666839474272, 1154118805125922900, 627729942052369080483, 1153907838544838788, 1153907424080494720, 1009581542021988452,
  1009581542021988448, 520367792607500183555]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_161 : checkCert 18 5 [(14, 1), (3, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_161 = true := rfl

private def c5_11_171 : Cert :=
  decode [1153977792824672388, 1081990567530987644, 1081639136059850852, 1081639136059850848, 1226178668984861020, 553799237699150809179, 556107268534776637443]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_171 : checkCert 18 5 [(15, 1), (2, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_171 = true := rfl

private def c5_11_178 : Cert :=
  decode [1153696594739134616, 591846744662842804227]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11_178 : checkCert 18 5 [(16, 1), (1, 16), (11, 0), (6, 17), (0, 5), (17, 12)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_11_178 = true := rfl

private def c5_11 : Cert :=
  .V 1 (.cons 1 c5_11_1 (.cons 2 c5_11_2 (.cons 3 c5_11_6 (.cons 4 c5_11_13 (.cons 5 c5_11_27 (.cons 7 c5_11_41 (.cons 8 c5_11_61 (.cons 9 c5_11_82 (.cons 10 c5_11_103 (.cons 12
  c5_11_123 (.cons 13 c5_11_140 (.cons 14 c5_11_161 (.cons 15 c5_11_171 (.cons 16 c5_11_178 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_11 : checkCert 18 5 [(11, 0), (6, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] c5_11 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h5_11_1 (checkedVCons h5_11_2 (checkedVCons h5_11_6 (checkedVCons h5_11_13 (checkedVCons h5_11_27 (checkedVCons h5_11_41 (checkedVCons h5_11_61 (checkedVCons h5_11_82
  (checkedVCons h5_11_103 (checkedVCons h5_11_123 (checkedVCons h5_11_140 (checkedVCons h5_11_161 (checkedVCons h5_11_171 (checkedVCons h5_11_178 (by rfl)))))))))))))))

private def c5_12_1 : Cert :=
  decode [1154118875252588544]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_1 : checkCert 18 5 [(1, 1), (16, 16), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_12_1 = true := rfl

private def c5_12_2 : Cert :=
  decode [1154118876059992416, 1154118667686969636, 590908864542715940867]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_2 : checkCert 18 5 [(1, 2), (16, 15), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] c5_12_2 = true := rfl

private def c5_12_5 : Cert :=
  decode [1156372118245214704, 1154118529508442548, 1154118117124473184, 1154118666946871588, 865677460178666040, 1154118804386349228, 592062524752003076375, 590908864542715947011]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_5 : checkCert 18 5 [(1, 3), (16, 14), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c5_12_5 = true := rfl

private def c5_12_13 : Cert :=
  decode [865395985202086456, 865887879216562684, 865887810497085876, 865606541745914496, 1226106169936904400, 1082061279740362900, 443190830814524873055, 1009651910766297368,
  627766359043128436739]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_13 : checkCert 18 5 [(1, 4), (16, 13), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c5_12_13 = true := rfl

private def c5_12_22 : Cert :=
  decode [1081709436155854908, 1009651910766166072, 865607091434553396, 865466353946329132, 1226105342619549736, 1226105548643762212, 1226105617363238944, 865888497088200732,
  1226105754801799192, 1225894992166518800, 1010003685029380108, 1082061279067242504, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_22 : checkCert 18 5 [(1, 6), (16, 11), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c5_12_22 = true := rfl

private def c5_12_35 : Cert :=
  decode [1081709436155854908, 1009651910766166072, 865607091434553396, 865466353946263596, 865395985202085928, 865325616457908260, 865255247713730592, 865888497088200732,
  865888497020764184, 865888496886546448, 1010003685029969932, 1082061279876743176, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_35 : checkCert 18 5 [(1, 7), (16, 10), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c5_12_35 = true := rfl

private def c5_12_48 : Cert :=
  decode [1081709504875331644, 1009651842113929272, 1226035729655398560, 444344844169612625975, 865466285293895724, 865395916549718056, 865325547805540388, 865677460178665748,
  1228289729231913116, 627766076089844109347, 865818197063172124, 865818196996063256, 1225894992166518800, 1010003685029380108, 1082061279067242504, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_48 : checkCert 18 5 [(1, 8), (16, 9), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c5_12_48 = true := rfl

private def c5_12_64 : Cert :=
  decode [1081709436155854908, 1009651842113798200, 865607022782251060, 865466285293895724, 865395916549718056, 1228428198975439052, 1226037860696653976, 628955273060870524967,
  865817579258970144, 865818197063172124, 865818196996063256, 1225894992166518800, 1010003685029380108, 1228428198975438856, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_64 : checkCert 18 5 [(1, 9), (16, 8), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c5_12_64 = true := rfl

private def c5_12_79 : Cert :=
  decode [1081709436155854908, 1009651842113929272, 865607022782185524, 865466285293895724, 1227585425463052328, 865817647978446884, 865817579258970144, 865818197063172124,
  865818196996063256, 1225894992166518800, 1010003685029380108, 1082061279067242504, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_79 : checkCert 18 5 [(1, 10), (16, 7), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c5_12_79 = true := rfl

private def c5_12_92 : Cert :=
  decode [1081709504875331644, 1009651842113798200, 865607022782185524, 865817785417465900, 865817716697923624, 865817647978446884, 865817579258970144, 865818197063172124,
  865818196996063256, 865818196861845520, 1010002929853923340, 1082060523962499080, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_92 : checkCert 18 5 [(1, 11), (16, 6), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c5_12_92 = true := rfl

private def c5_12_105 : Cert :=
  decode [1081709504875331644, 1009651842113929272, 867861023768774708, 865817785417400364, 865817716697923624, 865817647978446884, 865817579258970144, 865818197063172124,
  865818196996063256, 865818196861845520, 1010002929853923340, 1082060523962499080, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_105 : checkCert 18 5 [(1, 13), (16, 4), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 16] c5_12_105 = true := rfl

private def c5_12_118 : Cert :=
  decode [1010002929121427676, 1081990636254658768, 1153978207289016524, 1082060523962499220, 590728755740919472131]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_118 : checkCert 18 5 [(1, 14), (16, 3), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16] c5_12_118 = true := rfl

private def c5_12_123 : Cert :=
  decode [1153907492799971608, 1153767101056483548, 590728755740919468035]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_123 : checkCert 18 5 [(1, 15), (16, 2), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16] c5_12_123 = true := rfl

private def c5_12_126 : Cert :=
  decode [1156021039766243328]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12_126 : checkCert 18 5 [(1, 16), (16, 1), (12, 0), (5, 17), (0, 5), (17, 12)] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] [2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15] c5_12_126 = true := rfl

private def c5_12 : Cert :=
  .C 1 (.cons 1 c5_12_1 (.cons 2 c5_12_2 (.cons 3 c5_12_5 (.cons 4 c5_12_13 (.cons 6 c5_12_22 (.cons 7 c5_12_35 (.cons 8 c5_12_48 (.cons 9 c5_12_64 (.cons 10 c5_12_79 (.cons 11
  c5_12_92 (.cons 13 c5_12_105 (.cons 14 c5_12_118 (.cons 15 c5_12_123 (.cons 16 c5_12_126 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_12 : checkCert 18 5 [(12, 0), (5, 17), (0, 5), (17, 12)] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16] c5_12 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_12_1 (checkedCCons h5_12_2 (checkedCCons h5_12_5 (checkedCCons h5_12_13 (checkedCCons h5_12_22 (checkedCCons h5_12_35 (checkedCCons h5_12_48 (checkedCCons h5_12_64
  (checkedCCons h5_12_79 (checkedCCons h5_12_92 (checkedCCons h5_12_105 (checkedCCons h5_12_118 (checkedCCons h5_12_123 (checkedCCons h5_12_126 (by rfl)))))))))))))))

private def c6_6_1 : Cert :=
  decode [1154118530315124736]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_1 : checkCert 18 6 [(1, 1), (16, 16), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_6_1 = true := rfl

private def c6_6_2 : Cert :=
  decode [1154118530248016296, 1154118530248016236, 1154118530315125088, 1154118667349328164, 590908864542715944963]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_2 : checkCert 18 6 [(1, 2), (16, 15), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_6_2 = true := rfl

private def c6_6_7 : Cert :=
  decode [1154118530315125304, 1154118530315125244, 1154118530315125160, 1154118530315125100, 1154118530315124960, 590908864542715947011]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_7 : checkCert 18 6 [(1, 3), (16, 14), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_6_7 = true := rfl

private def c6_6_13 : Cert :=
  decode [1155950730480585272, 1154118529843659260, 1155950730346367400, 1154118529977745772, 1226106169936904400, 1082061213302587540, 591846774212217803051, 1226106169936904488,
  627766359043128428755, 1154121074946933016, 1009933387892326620, 592062735958194262223, 1084244568517773464, 1081990979445194900, 627766359043128444931]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_13 : checkCert 18 6 [(1, 4), (16, 13), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_6_13 = true := rfl

private def c6_6_28 : Cert :=
  decode [796084904103643776, 796084904170752580, 1015991295453894936, 1225965361717903580, 1226106169936904400, 1082060935939621012, 627766146699005796723, 1226105755271496048,
  627766359043128428899, 939777948970780964, 796084903700990160, 1083893137046636692, 627766359043128440835]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_28 : checkCert 18 6 [(1, 5), (16, 12), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_6_28 = true := rfl

private def c6_6_41 : Cert :=
  decode [796084903700990012, 1082063412258734232, 407595470729266595899, 1225754255014298112, 1081779804157640908, 627586178361161945143, 1226105686082322944, 1009651910766166292,
  1226178529467629792, 1081709435413463244, 1081709504804618440, 1226035386795557020, 1082063412258734232, 627803477456170530867, 796084904036534312, 796084904103643172,
  796084904170752032, 1225754255013904412, 1225753980538519572, 937945748132331536, 1010003342170193932, 1086147137974439944, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_41 : checkCert 18 6 [(1, 7), (16, 10), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_6_41 = true := rfl

private def c6_6_64 : Cert :=
  decode [796084903700990012, 1226178600265384088, 407595470729266595899, 1226105686015214080, 1226178598185009356, 1226106029612597420, 627586178361161947191, 1226178600334590104,
  407595470797986072627, 1226178600265384088, 407595470866705549355, 1226178600265384088, 407595470901065287719, 1226178600265384088, 627586178532792862755, 1225753843099697180,
  1225753980538519572, 937945748132331536, 1226178529465532428, 1082060936208056328, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_64 : checkCert 18 6 [(1, 8), (16, 9), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_6_64 = true := rfl

private def c6_6_85 : Cert :=
  decode [1226178666906583264, 627730330245035722815, 1009933385273639548, 1009722210119778652, 1009863016998633668, 627803477456170522683, 1225683885867008512, 1226178598185009356,
  1226035729587896492, 627586178361161947191, 1225965018051444960, 1226035386795557020, 407595470797986074675, 1225754049257931048, 1226035729789223072, 627586178464140496939,
  937875241278374236, 1081990429354229956, 627803477456170520615, 1226178600265384088, 627585932482706409507, 1225753843099697180, 1225753980538519572, 1225894649307660924,
  1081990978976022724, 627803477456170520595, 1010003342170193932, 1082060936208056328, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_85 : checkCert 18 6 [(1, 9), (16, 8), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_6_85 = true := rfl

private def c6_6_114 : Cert :=
  decode [1225683886605206016, 555926983955168888895, 1009933384938094888, 1082063341391773900, 1225754186697539744, 407595470729266599995, 1225683885867008512, 1226035801261932748,
  627586178361161945143, 865607022782185820, 1225754049257931048, 1009651842113798416, 1081709436151660744, 1082061279537004740, 1226035729655005348, 1226035729655005344,
  627586178395488139315, 1225754049257931048, 1225754186697277600, 627586178464140496939, 1225965018051444960, 1226035386795557020, 627586178498466680871, 1226178600265384088,
  627585932482706409507, 1225753843099697180, 1225753980471410852, 412031346252534777879, 937945748132331536, 1010003342170193932, 1082060936208056328, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_114 : checkCert 18 6 [(1, 10), (16, 7), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_6_114 = true := rfl

private def c6_6_146 : Cert :=
  decode [1081990981930254848, 555926983955168888895, 1009933385072116348, 1225753980539109748, 520187543272394068027, 1225683885867008512, 1081990981930254540, 1226035729587896492,
  627586178361161947191, 1153766823293092188, 1225754049258455336, 1154120935159169296, 1153978204806054084, 1225754186697408672, 627586178395488135219, 1153766617134727588,
  1225824005685379440, 1153836985878839644, 1225894374429557032, 1153907354623213840, 1225472780372672708, 1226035111917912224, 407595154516594407467, 1010003136011960544,
  1082060730049888412, 627585897298367877159, 1154121006227456152, 627585932482706409507, 1153767098171064740, 1225753980135866736, 1153837466915176796, 1225754048855277864,
  1153907835726922000, 1225683886605205700, 1226035318076342432, 407595260069710673951, 1225753980538519572, 937945748132331536, 1010003342170193932, 1082060936208056328, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_146 : checkCert 18 6 [(1, 12), (16, 5), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_6_146 = true := rfl

private def c6_6_187 : Cert :=
  decode [1081990979849879612, 1154118944712360140, 517085893535719229499, 1153837467655275132, 1153837467655274676, 590908899692728291383, 1154118599034602108, 1154118599034601820,
  1154118599034601652, 590908899692728293427, 1081990979849879756, 1226035111917912236, 407595154516594397227, 1225683336916500992, 1081990979849879756, 1226035180637388972,
  407595189700966488103, 1225613105611276800, 1081990979849879756, 1225613449208660140, 407595224885338576931, 1081990979849879756, 796084492256544940, 407595260069710663711,
  1154118944645251236, 412031346252534777879, 1154118944511033980, 1154118944511033524, 590908899692728291347, 1154118944578142364, 520367792607500175375, 1086147137706004488,
  1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_187 : checkCert 18 6 [(1, 13), (16, 4), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_6_187 = true := rfl

private def c6_6_220 : Cert :=
  decode [1086498225512976444, 1153907836399452216, 1153978205143630028, 595380590227058853943, 1153767098911097068, 1154118944643154100, 590908899348057165875, 1153837467655274844,
  1225754257430413548, 1153626361287082164, 590908899348057167915, 1153837467655274844, 1153978205143630020, 1153555992542904500, 416608061066791884839, 1154118944645251224,
  627585932482706409507, 1154118944645251224, 627585967667044943903, 1225824418002108712, 627586038035722012695, 937945747863896432, 480228223043753740307, 1010003342170193932,
  1086147008856985608, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_220 : checkCert 18 6 [(1, 14), (16, 3), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_6_220 = true := rfl

private def c6_6_246 : Cert :=
  decode [1154120591159132332, 590908899692728289923, 1225753774380286532, 1153626362829930668, 590908899692728289851, 1154120385606779040, 410913327679398742311,
  1153837469735649632, 1154121074946933028, 1153907838479827224, 1154121074946932956, 627586143590281126055, 590908899348057171971]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_246 : checkCert 18 6 [(1, 15), (16, 2), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_6_246 = true := rfl

private def c6_6_259 : Cert :=
  decode [1156315768351558196, 1156311370235709860, 1158553620919224512, 1158553620919224504, 627586179357695025155]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_259 : checkCert 18 6 [(1, 16), (16, 1), (6, 0), (11, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_6_259 = true := rfl

private def c6_6 : Cert :=
  .C 1 (.cons 1 c6_6_1 (.cons 2 c6_6_2 (.cons 3 c6_6_7 (.cons 4 c6_6_13 (.cons 5 c6_6_28 (.cons 7 c6_6_41 (.cons 8 c6_6_64 (.cons 9 c6_6_85 (.cons 10 c6_6_114 (.cons 12 c6_6_146
  (.cons 13 c6_6_187 (.cons 14 c6_6_220 (.cons 15 c6_6_246 (.cons 16 c6_6_259 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6 : checkCert 18 6 [(6, 0), (11, 17), (0, 6), (17, 11)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] c6_6 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_6_1 (checkedCCons h6_6_2 (checkedCCons h6_6_7 (checkedCCons h6_6_13 (checkedCCons h6_6_28 (checkedCCons h6_6_41 (checkedCCons h6_6_64 (checkedCCons h6_6_85
  (checkedCCons h6_6_114 (checkedCCons h6_6_146 (checkedCCons h6_6_187 (checkedCCons h6_6_220 (checkedCCons h6_6_246 (checkedCCons h6_6_259 (by rfl)))))))))))))))

private def c6_7_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_1 : checkCert 18 6 [(1, 1), (16, 16), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_7_1 = true := rfl

private def c6_7_2 : Cert :=
  decode [1154118598563004780, 1154118461595648352, 1154118667754078500, 1154118461459333328, 1153978205009412244, 590908652336971786243]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_2 : checkCert 18 6 [(1, 2), (16, 15), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_7_2 = true := rfl

private def c6_7_8 : Cert :=
  decode [1154118460855747056, 1154118461191291316, 1154118460788638120, 1154118598563004780, 1154118460587311312, 1153978204672163992, 590908864542715949059]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_8 : checkCert 18 6 [(1, 3), (16, 14), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_7_8 = true := rfl

private def c6_7_15 : Cert :=
  decode [1081357661083664444, 1011554068103104568, 1154118460721528884, 1154118460788637744, 1154118460855746604, 1154118460989964324, 1154118461057073184, 1154118461191225368,
  1154118598563004436, 1153837467183611920, 1009933385340223500, 1082061279874580488, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_15 : checkCert 18 6 [(1, 4), (16, 13), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_7_15 = true := rfl

private def c6_7_28 : Cert :=
  decode [1226105686082388392, 1226105823856755052, 1081357592367857872, 1081990844558409876, 627766216998996939051, 1226105892576166184, 627766359043128428827, 1010003685364924636,
  1227937886719379664, 1082061279402786964, 627766359043128440835]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_28 : checkCert 18 6 [(1, 5), (16, 12), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_7_28 = true := rfl

private def c6_7_39 : Cert :=
  decode [1081357661083664444, 1226178666839474336, 517915682832517171259, 1225683817952903332, 481022194684896741431, 1225683885934182448, 1225683886001291308, 1225683886135509028,
  1225683886202617888, 1225683543074930712, 1225824211843743764, 937945679412854800, 1010003273450717196, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_39 : checkCert 18 6 [(1, 7), (16, 10), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_7_39 = true := rfl

private def c6_7_54 : Cert :=
  decode [1081357661083664444, 1226035318076407968, 517915682832282290235, 1225683885867073588, 1225683885934182448, 1225683886001291308, 1225683886135509028, 1228289660510339224,
  627550149735773898787, 1225683543074930712, 1225824211843743764, 937945679412854800, 1010003273450717196, 1082060867488907272, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_54 : checkCert 18 6 [(1, 8), (16, 9), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_7_54 = true := rfl

private def c6_7_69 : Cert :=
  decode [1081357592431296572, 1226178600265384088, 517915647682504820795, 1225683885867073588, 1225683885934182448, 1225683886001291308, 1226178600265384088, 259733288244609026087,
  1225683405636042784, 1225683543074930712, 1225824211843743764, 937945679412854800, 1010003273450979340, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_69 : checkCert 18 6 [(1, 9), (16, 8), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_7_69 = true := rfl

private def c6_7_84 : Cert :=
  decode [1081990292653604924, 1226178529467629720, 518239590196091815995, 1225683885867073588, 1225683885934182448, 1225683886001291308, 1225683336916566052, 1225683405636042784,
  1225683543074930712, 1225824211843743764, 937945679413051408, 1010003273450717196, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_84 : checkCert 18 6 [(1, 10), (16, 7), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_7_84 = true := rfl

private def c6_7_98 : Cert :=
  decode [1081990292653604924, 1012186699602200632, 1225683885867073588, 868071511526344752, 1225683199477612588, 1225683336916566052, 1225683405636042784, 1225683543074996248,
  1225824211843743764, 937945679412854800, 1010003273450717196, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_98 : checkCert 18 6 [(1, 12), (16, 5), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_7_98 = true := rfl

private def c6_7_111 : Cert :=
  decode [1081990292653604924, 1012186699601741880, 940129105564272692, 1225683130758135856, 1225683199477612588, 1225683336916566052, 1225683405636042784, 1155669255437027352,
  1225824211843874836, 937945679413051408, 1010003273450979340, 1082060867488907272, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_111 : checkCert 18 6 [(1, 13), (16, 4), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_7_111 = true := rfl

private def c6_7_124 : Cert :=
  decode [1081990292653604924, 1012186699602200632, 1156090781445130292, 1156020412701345840, 1155950043956906028, 1155668706419410980, 1155668637699934240, 1155669255437027352,
  1155669255369918484, 937945679144419696, 480228187859381651475, 1010003273115173304, 517121676006767200271, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_124 : checkCert 18 6 [(1, 14), (16, 3), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_7_124 = true := rfl

private def c6_7_139 : Cert :=
  decode [1154118944240501376, 1225683405636108868, 1153696042970644976, 1225824211843744108, 1010003273450717404, 1153977517881753808, 1153767098911097256, 1225824211776635244,
  1153837469129572704, 1154118944106283300, 590548610587895537839, 590908899692728301571]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_139 : checkCert 18 6 [(1, 15), (16, 2), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_7_139 = true := rfl

private def c6_7_151 : Cert :=
  decode [1153414705298079900, 627549868501281802879, 1156313569328237036, 1153907698826281232, 590836489189045831875, 1153977517881753824, 627550114791886424251,
  627550150560676061187]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_151 : checkCert 18 6 [(1, 16), (16, 1), (7, 0), (10, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_7_151 = true := rfl

private def c6_7 : Cert :=
  .C 1 (.cons 1 c6_7_1 (.cons 2 c6_7_2 (.cons 3 c6_7_8 (.cons 4 c6_7_15 (.cons 5 c6_7_28 (.cons 7 c6_7_39 (.cons 8 c6_7_54 (.cons 9 c6_7_69 (.cons 10 c6_7_84 (.cons 12 c6_7_98 (.cons
  13 c6_7_111 (.cons 14 c6_7_124 (.cons 15 c6_7_139 (.cons 16 c6_7_151 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7 : checkCert 18 6 [(7, 0), (10, 17), (0, 6), (17, 11)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] c6_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_7_1 (checkedCCons h6_7_2 (checkedCCons h6_7_8 (checkedCCons h6_7_15 (checkedCCons h6_7_28 (checkedCCons h6_7_39 (checkedCCons h6_7_54 (checkedCCons h6_7_69
  (checkedCCons h6_7_84 (checkedCCons h6_7_98 (checkedCCons h6_7_111 (checkedCCons h6_7_124 (checkedCCons h6_7_139 (checkedCCons h6_7_151 (by rfl)))))))))))))))

private def c6_8_1 : Cert :=
  decode [1154118392876171264]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_1 : checkCert 18 6 [(1, 1), (16, 16), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_8_1 = true := rfl

private def c6_8_2 : Cert :=
  decode [1154118392876171760, 1154118392876171700, 1154118392876171628, 1156372393599240544, 1153837467116765476, 1154052834292007084, 516797663124402473243, 590908617152599699459]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_2 : checkCert 18 6 [(1, 2), (16, 15), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_8_2 = true := rfl

private def c6_8_10 : Cert :=
  decode [1154118876059992632, 1154118876059992572, 1154118876059992500, 1154118876059992488, 1153837467116503332, 1009651292291006884, 1154118805125922980, 590908864266764292379,
  590908864542715949059]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_10 : checkCert 18 6 [(1, 3), (16, 14), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_8_10 = true := rfl

private def c6_8_19 : Cert :=
  decode [1154118392404705788, 1154118392136335856, 1154118392069226920, 1154118598495895916, 1153837467116503332, 1009370435789848856, 1226106170006110416, 1154118598495895916,
  1154121074946933088, 1153837400946966820, 553691151271821580495, 1081990979784933528, 1081990981930254484, 627766359043128446979]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_19 : checkCert 18 6 [(1, 4), (16, 13), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_8_19 = true := rfl

private def c6_8_33 : Cert :=
  decode [1081428029827776572, 1009370023472595436, 1226106030419673248, 628920124526224740411, 937312841751920692, 1226105617362976816, 793197653676064812, 1226105617497194536,
  1226105617698455580, 1226105755070234648, 1226105823789645844, 937946091259953168, 1225965361717903372, 1082061279335677960, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_33 : checkCert 18 6 [(1, 5), (16, 12), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_8_33 = true := rfl

private def c6_8_48 : Cert :=
  decode [1081428029827776572, 1009370435789848632, 937312841751920692, 1225613517190070320, 1225613517257179180, 1225613517324288040, 1227867106597931036, 1225753774380285976,
  1225824143124463636, 937945610693640208, 1010003204731568140, 1082060798769496072, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_48 : checkCert 18 6 [(1, 7), (16, 10), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_8_48 = true := rfl

private def c6_8_61 : Cert :=
  decode [1226178598185009212, 1009370435789848632, 937312841751920692, 1225613517190070320, 1225613517257179180, 1225613517324288040, 1225613105611341852, 1225753774380154904,
  1225824143124267028, 937945610693378064, 1010003204731240460, 1226035801259835400, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_61 : checkCert 18 6 [(1, 8), (16, 9), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_8_61 = true := rfl

private def c6_8_74 : Cert :=
  decode [1226035801259835452, 1009370367137480760, 937312773099552820, 1225613517190070320, 1225613517257179180, 1225613517324288040, 1225613105611341852, 1225753774380154904,
  1225824143124267028, 937945610693378064, 1010003204731240460, 1226178598185009160, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_74 : checkCert 18 6 [(1, 9), (16, 8), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_8_74 = true := rfl

private def c6_8_87 : Cert :=
  decode [1081990361373016124, 1009932767335088184, 937875173297160244, 1225613517190070320, 1225613517257179180, 1226035249356996768, 1228289660512436376, 627514120870102569003,
  1225613105611341852, 1225753774380154904, 1225824143124267028, 937945610693378064, 1010003204731568140, 1082060798769102856, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_87 : checkCert 18 6 [(1, 10), (16, 7), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_8_87 = true := rfl

private def c6_8_102 : Cert :=
  decode [1081990361373016124, 1009932767335088184, 937875173297160244, 1081990981930254540, 1228289660512436376, 444452649085827026995, 1225612830733500460, 1225612899452977192,
  1225613105611341852, 1225753774380154904, 1225824143124463636, 937945610693378064, 1010003204731240460, 1082060798769102856, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_102 : checkCert 18 6 [(1, 12), (16, 5), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_8_102 = true := rfl

private def c6_8_117 : Cert :=
  decode [1081990979849879612, 1009932767335088184, 1081990704969875660, 1153837467655274648, 590764783439500546103, 1225612762014023728, 1225612830733500460, 1225612899452977192,
  1225613105611407388, 1225753774380285976, 1153485623127506964, 937945610693640208, 1010003204731568140, 1082060798769496072, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_117 : checkCert 18 6 [(1, 13), (16, 4), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_8_117 = true := rfl

private def c6_8_132 : Cert :=
  decode [1081990361373016124, 1153907217519542764, 590800811926208120891, 1153836849178411060, 1153766480434233392, 1153696111690055724, 1153625742945878056, 1153485623261724700,
  1153485623194615832, 1153485623127506964, 1153485623060398096, 1016202807034255372, 1155739623912704008, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_132 : checkCert 18 6 [(1, 14), (16, 3), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_8_132 = true := rfl

private def c6_8_146 : Cert :=
  decode [1153625742945878584, 1225753774380155316, 1154118324020379820, 481382200908452989223, 1153907217922588952, 1225613380422205672, 1154118324156694748, 591738687889981051055,
  1153979785691594900, 590908899692728299523]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_146 : checkCert 18 6 [(1, 15), (16, 2), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_8_146 = true := rfl

private def c6_8_156 : Cert :=
  decode [1226035249356996768, 1153485488506601624, 592062920476230422531]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_156 : checkCert 18 6 [(1, 16), (16, 1), (8, 0), (9, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_8_156 = true := rfl

private def c6_8 : Cert :=
  .C 1 (.cons 1 c6_8_1 (.cons 2 c6_8_2 (.cons 3 c6_8_10 (.cons 4 c6_8_19 (.cons 5 c6_8_33 (.cons 7 c6_8_48 (.cons 8 c6_8_61 (.cons 9 c6_8_74 (.cons 10 c6_8_87 (.cons 12 c6_8_102
  (.cons 13 c6_8_117 (.cons 14 c6_8_132 (.cons 15 c6_8_146 (.cons 16 c6_8_156 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8 : checkCert 18 6 [(8, 0), (9, 17), (0, 6), (17, 11)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] c6_8 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_8_1 (checkedCCons h6_8_2 (checkedCCons h6_8_10 (checkedCCons h6_8_19 (checkedCCons h6_8_33 (checkedCCons h6_8_48 (checkedCCons h6_8_61 (checkedCCons h6_8_74
  (checkedCCons h6_8_87 (checkedCCons h6_8_102 (checkedCCons h6_8_117 (checkedCCons h6_8_132 (checkedCCons h6_8_146 (checkedCCons h6_8_156 (by rfl)))))))))))))))

private def c6_9_1 : Cert :=
  decode [1154118324156694528]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_1 : checkCert 18 6 [(1, 1), (16, 16), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_9_1 = true := rfl

private def c6_9_2 : Cert :=
  decode [1154118876059992560, 1154118876059992500, 1154118876059992488, 1154118323282706784, 1154118667754078500, 1153907836332343516, 590908864542715949059]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_2 : checkCert 18 6 [(1, 2), (16, 15), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_9_2 = true := rfl

private def c6_9_9 : Cert :=
  decode [1154118876059992632, 1154118876059992572, 1154118876059992560, 1154118876059992428, 1154118323282706784, 1153907836332343516, 590908864542715949059]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_9 : checkCert 18 6 [(1, 3), (16, 14), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_9_9 = true := rfl

private def c6_9_16 : Cert :=
  decode [1226106170006110268, 1009440804533960760, 937383210496032820, 1154118323349815344, 793268022420176940, 649223203088498728, 1154118460989964316, 1154118529709375512,
  1154118598428786708, 1153837467049394192, 1009933385206005772, 1081990981930254344, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_16 : checkCert 18 6 [(1, 4), (16, 13), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_9_16 = true := rfl

private def c6_9_29 : Cert :=
  decode [1081498398571888700, 1009440804533960760, 1226105548576456756, 865325616458104880, 793268022420176940, 649223203088498728, 1226105686283714588, 1226105755003125784,
  1226105823722536980, 937946091192844304, 1010003685230706700, 1082061279268569096, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_29 : checkCert 18 6 [(1, 5), (16, 12), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_9_29 = true := rfl

private def c6_9_42 : Cert :=
  decode [1083752399558412348, 1009440804533960760, 937383210496032820, 865325616458104880, 793268022420176940, 649223203088498728, 1226105686283714588, 1225754254879621144,
  1225824623623733268, 937946091192844304, 1010003685230706700, 1082061279268569096, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_42 : checkCert 18 6 [(1, 7), (16, 10), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_9_42 = true := rfl

private def c6_9_55 : Cert :=
  decode [1226178598185009212, 1009440804533960760, 937383210496032820, 865325616458104880, 793268022420176940, 649223203088498728, 649715714974285852, 649715714907176984,
  649715714840068116, 937945541974229008, 1010003136012156940, 1226035801259835400, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_55 : checkCert 18 6 [(1, 8), (16, 9), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_9_55 = true := rfl

private def c6_9_68 : Cert :=
  decode [1226035801259835452, 1009440735881592888, 937383141843664948, 865325547805737008, 793267953767809068, 649223134436130856, 1225683336916566044, 1225753705660678168,
  1225824074404790292, 937945541973901328, 1010003136011763724, 1226178598185009160, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_68 : checkCert 18 6 [(1, 9), (16, 8), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_9_68 = true := rfl

private def c6_9_81 : Cert :=
  decode [1081498329919520828, 1009440735881592888, 937383141843664948, 865325547805737008, 793267953767809068, 651477135422654504, 1225683336916566044, 1225753705660678168,
  1225824074404790292, 937945541973901328, 1010003136011763724, 1082060730050084872, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_81 : checkCert 18 6 [(1, 10), (16, 7), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_9_81 = true := rfl

private def c6_9_94 : Cert :=
  decode [1081990430092427324, 1009932836054499384, 937875242016571444, 868071648965167152, 1153696180409466924, 1153555511640588328, 1225683336916566044, 1225753705660678168,
  1225824074404790292, 937945541974229008, 1010003136011763724, 1082060730049626120, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_94 : checkCert 18 6 [(1, 12), (16, 5), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_9_94 = true := rfl

private def c6_9_107 : Cert :=
  decode [1081990979849879612, 1009932836054499384, 940129243003095092, 1153766549153644592, 1153696180409466924, 1153555511640588328, 1153555992005836828, 1153555991938727960,
  1153555991871619092, 1153907836399452432, 1154118944511033572, 480228117490637475859, 1010003136012156940, 1082060730050084872, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_107 : checkCert 18 6 [(1, 13), (16, 4), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_9_107 = true := rfl

private def c6_9_122 : Cert :=
  decode [1081990430092427324, 1153907836399452216, 1153836917897822260, 1153766549153644592, 1153696180409466924, 1153555511640588328, 1153555992005836828, 1153555991938727960,
  1153555991871619092, 1225894443148837088, 1153555855237972160, 590908899451136380947, 1154118738484723892, 518275653904752445455, 1086004059853228040, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_122 : checkCert 18 6 [(1, 14), (16, 3), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_9_122 = true := rfl

private def c6_9_138 : Cert :=
  decode [1153555992678564276, 1153555992678564264, 1153836917897822560, 1155809993401633060, 1010003136011763932, 1153977655387816144, 590620668251424698371]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_138 : checkCert 18 6 [(1, 15), (16, 2), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_9_138 = true := rfl

private def c6_9_145 : Cert :=
  decode [1155809993141258240]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_145 : checkCert 18 6 [(1, 16), (16, 1), (9, 0), (8, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_9_145 = true := rfl

private def c6_9 : Cert :=
  .C 1 (.cons 1 c6_9_1 (.cons 2 c6_9_2 (.cons 3 c6_9_9 (.cons 4 c6_9_16 (.cons 5 c6_9_29 (.cons 7 c6_9_42 (.cons 8 c6_9_55 (.cons 9 c6_9_68 (.cons 10 c6_9_81 (.cons 12 c6_9_94 (.cons
  13 c6_9_107 (.cons 14 c6_9_122 (.cons 15 c6_9_138 (.cons 16 c6_9_145 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9 : checkCert 18 6 [(9, 0), (8, 17), (0, 6), (17, 11)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] c6_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_9_1 (checkedCCons h6_9_2 (checkedCCons h6_9_9 (checkedCCons h6_9_16 (checkedCCons h6_9_29 (checkedCCons h6_9_42 (checkedCCons h6_9_55 (checkedCCons h6_9_68
  (checkedCCons h6_9_81 (checkedCCons h6_9_94 (checkedCCons h6_9_107 (checkedCCons h6_9_122 (checkedCCons h6_9_138 (checkedCCons h6_9_145 (by rfl)))))))))))))))

private def c6_10_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_1 : checkCert 18 6 [(1, 1), (16, 16), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_10_1 = true := rfl

private def c6_10_2 : Cert :=
  decode [1154118876059992560, 1156372255616928168, 1154118876059992428, 1154118254563295584, 1154118667754078500, 1153978205076521108, 590908864542715949059]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_2 : checkCert 18 6 [(1, 2), (16, 15), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_10_2 = true := rfl

private def c6_10_9 : Cert :=
  decode [1156372255684037104, 1156372530628790708, 1156372255616928168, 1154118598361678188, 1154118944173392512, 1154118599034601836, 1154118944643154212, 592062877800562956495,
  1081990979176759444, 590908864542715949059]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_9 : checkCert 18 6 [(1, 3), (16, 14), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_10_9 = true := rfl

private def c6_10_19 : Cert :=
  decode [1081568767316000828, 1009511173278072888, 937453579240144948, 865395985202217008, 1156372255684036652, 721210428382183460, 721772759860314144, 721772622421360664,
  721772553701883924, 940129792087951376, 1012187386125420556, 1081990979177283592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_19 : checkCert 18 6 [(1, 4), (16, 13), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_10_19 = true := rfl

private def c6_10_32 : Cert :=
  decode [1081568767316000828, 1009511173278072888, 1226106170006110260, 1228359480910678064, 721351165870538796, 721210428382183460, 721772759860314144, 1226105754936016920,
  1226105823655428116, 1226106170006110224, 1225965361717903372, 1082061279201460232, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_32 : checkCert 18 6 [(1, 5), (16, 12), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_10_32 = true := rfl

private def c6_10_45 : Cert :=
  decode [1081568767316000828, 1226035729789485216, 518023769223473399867, 937453579240144948, 865395985202217008, 721351165870538796, 721210428382183460, 721772759860314144,
  1225754254812512280, 1225824623556624404, 937946091125735440, 1010003685163597836, 1082061279201460232, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_45 : checkCert 18 6 [(1, 7), (16, 10), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_10_45 = true := rfl

private def c6_10_59 : Cert :=
  decode [1083822768302524476, 1009511173278072888, 937453579240144948, 865395985202217008, 721351165870538796, 721210428382183460, 1228289660512436376, 627766076158563584035,
  1225754254812512280, 1225824623556624404, 937946091125735440, 1010003685163597836, 1082061279201460232, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_59 : checkCert 18 6 [(1, 8), (16, 9), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_10_59 = true := rfl

private def c6_10_73 : Cert :=
  decode [1226035801259835452, 1009511104625705016, 937453510587777076, 865395916549849136, 721351097218170924, 1226178600265384088, 370413752686765672487, 721703009054556192,
  721703008920338456, 721703008853229588, 721703008786120720, 1226178598185009356, 627803477386377299983, 1082060661330673672, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_73 : checkCert 18 6 [(1, 9), (16, 8), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_10_73 = true := rfl

private def c6_10_88 : Cert :=
  decode [1081568698663632956, 1009511104625705016, 937453510587777076, 865395916549849136, 721351097218170924, 721702459902722084, 721703009054556192, 1225753636941201432,
  1225824005685313556, 937945473254424592, 1010003067292286988, 1082060661330149384, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_88 : checkCert 18 6 [(1, 10), (16, 7), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_10_88 = true := rfl

private def c6_10_101 : Cert :=
  decode [1081990498811838524, 1009932904773910584, 937875310735982644, 867649917536372784, 1153625949104177196, 1153625811665223716, 1153626360817057824, 1225753636941201432,
  1225824005685313556, 937945473254424592, 1081990981930254540, 1228289660512436376, 517121570453885816847, 1082060661330149384, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_101 : checkCert 18 6 [(1, 12), (16, 5), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_10_101 = true := rfl

private def c6_10_116 : Cert :=
  decode [1081990979849879612, 1009932904773910584, 1081990704969875660, 1153837467655274648, 590764783439500546103, 1153766617873055792, 1153625949104177196, 1153625811665223716,
  1153626360817057824, 1153626360682840088, 1153626360615731220, 1153626360548622352, 1155880362204596236, 1082060661330673672, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_116 : checkCert 18 6 [(1, 13), (16, 4), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_10_116 = true := rfl

private def c6_10_131 : Cert :=
  decode [1081990498811838524, 1012186905760434232, 1153836986617233460, 1153766617873055792, 1153625949104177196, 1153625811665223716, 1153626360817057824, 1153626360682840088,
  1153626360615731220, 1153626360548622352, 1010003341566214584, 517121570453650933775, 1082060661330149384, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_131 : checkCert 18 6 [(1, 14), (16, 3), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_10_131 = true := rfl

private def c6_10_145 : Cert :=
  decode [1153766617873056168, 1153626361422741796, 1153907355363115288, 1153980337458577556, 590656697048443658243]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_145 : checkCert 18 6 [(1, 15), (16, 2), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_10_145 = true := rfl

private def c6_10_150 : Cert :=
  decode [1153626225994956952, 591810716965369022467]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10_150 : checkCert 18 6 [(1, 16), (16, 1), (10, 0), (7, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_10_150 = true := rfl

private def c6_10 : Cert :=
  .C 1 (.cons 1 c6_10_1 (.cons 2 c6_10_2 (.cons 3 c6_10_9 (.cons 4 c6_10_19 (.cons 5 c6_10_32 (.cons 7 c6_10_45 (.cons 8 c6_10_59 (.cons 9 c6_10_73 (.cons 10 c6_10_88 (.cons 12
  c6_10_101 (.cons 13 c6_10_116 (.cons 14 c6_10_131 (.cons 15 c6_10_145 (.cons 16 c6_10_150 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_10 : checkCert 18 6 [(10, 0), (7, 17), (0, 6), (17, 11)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] c6_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_10_1 (checkedCCons h6_10_2 (checkedCCons h6_10_9 (checkedCCons h6_10_19 (checkedCCons h6_10_32 (checkedCCons h6_10_45 (checkedCCons h6_10_59 (checkedCCons h6_10_73
  (checkedCCons h6_10_88 (checkedCCons h6_10_101 (checkedCCons h6_10_116 (checkedCCons h6_10_131 (checkedCCons h6_10_145 (checkedCCons h6_10_150 (by rfl)))))))))))))))

private def c6_11_1 : Cert :=
  decode [1154118875319697408]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_1 : checkCert 18 6 [(1, 1), (16, 16), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_11_1 = true := rfl

private def c6_11_2 : Cert :=
  decode [1154118876059992488, 1154118876059992428, 1154118185843884384, 1154118667754078500, 590908864542715944963]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_2 : checkCert 18 6 [(1, 2), (16, 15), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_11_2 = true := rfl

private def c6_11_7 : Cert :=
  decode [1154118186045211192, 1154118460855747068, 1154118185910993320, 1154118598294569324, 1154118667754078500, 1009581404650340548, 1154118807340515476, 590908899622935075095,
  590908864542715947011]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_7 : checkCert 18 6 [(1, 3), (16, 14), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_11_7 = true := rfl

private def c6_11_16 : Cert :=
  decode [1081639136060112956, 1009581542022185016, 937523947984257076, 793479128652578864, 793549016427528540, 590908511255114287147, 793268022420045860, 793830353898176544,
  1154118460855746588, 1154118598294568980, 1153837466915176464, 1009933385071788044, 1082061279874580488, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_16 : checkCert 18 6 [(1, 4), (16, 13), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_11_16 = true := rfl

private def c6_11_30 : Cert :=
  decode [1081639136060112956, 1009581542022185016, 937523947984257076, 1226106170006110256, 793338391164223528, 793268022420045860, 793830353898176544, 793830285178699804,
  1226106170006110228, 793830902848684048, 1225965361717903372, 1084315280120875016, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_30 : checkCert 18 6 [(1, 5), (16, 12), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_11_30 = true := rfl

private def c6_11_43 : Cert :=
  decode [1081639136060112956, 1009581542022185016, 1226035729722441888, 481166309873039706167, 793479128652578864, 793338391164223528, 793268022420045860, 793830353898176544,
  1226105686149496860, 1225824623489515540, 937946091058626576, 1010003685096488972, 1082061279134351368, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_43 : checkCert 18 6 [(1, 7), (16, 10), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_11_43 = true := rfl

private def c6_11_57 : Cert :=
  decode [1081639136060112956, 1226178600332492956, 518059798020458809403, 937523947984257076, 793479128652578864, 793338391164223528, 793268022420045860, 1010003685298143456,
  1081639136059850952, 627803477456170520611, 793830903050010652, 1225824623489515540, 937946091058626576, 1226178529465532428, 1082061279134351368, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_57 : checkCert 18 6 [(1, 8), (16, 9), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_11_57 = true := rfl

private def c6_11_73 : Cert :=
  decode [1083893068394268732, 1009581473369817144, 937523879331889204, 793479060000210992, 793338322511855656, 1225894992233955624, 793690166232744132, 627803477456170520615,
  793760603092418592, 793760603025309724, 1225824623489515540, 937946091058626576, 1010003685096488972, 1082061279134351368, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_73 : checkCert 18 6 [(1, 9), (16, 8), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c6_11_73 = true := rfl

private def c6_11_88 : Cert :=
  decode [1081639067407745084, 1009581473369817144, 937523879331889204, 793479060000210992, 795592323498379304, 793760053940584484, 793760603092418592, 793760603025309724,
  793760602891091988, 793760602823983120, 1010002998573334540, 1086568594257154056, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_88 : checkCert 18 6 [(1, 10), (16, 7), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c6_11_88 = true := rfl

private def c6_11_101 : Cert :=
  decode [1081639067407745084, 1009581473369817144, 937523879331889204, 804748723149482032, 793760122660061224, 793760053940584484, 793760603092418592, 793760603025309724,
  1225823936965836820, 937945404534947856, 1010002998572810252, 1086568594257154056, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_101 : checkCert 18 6 [(1, 12), (16, 5), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16] c6_11_101 = true := rfl

private def c6_11_114 : Cert :=
  decode [1081990567531249724, 1009932973493321784, 940129380441917492, 1153696386567766064, 1153696249128812584, 1153696180409335844, 1153696729561169952, 1153696729494061084,
  1153696729359843348, 1153696729292734480, 1010002998573334540, 1086568594257154056, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_114 : checkCert 18 6 [(1, 13), (16, 4), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16] c6_11_114 = true := rfl

private def c6_11_127 : Cert :=
  decode [1153837055336644960, 1153696729292734756, 1153907424080494872, 1153696730166919388, 1081990567531249872, 1155950730145040532, 590692725845462626307]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_127 : checkCert 18 6 [(1, 14), (16, 3), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16] c6_11_127 = true := rfl

private def c6_11_134 : Cert :=
  decode [1153837055338414432, 1153696730166919460, 1153907836399452440, 1010002998572810460, 590692725845462622211]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_134 : checkCert 18 6 [(1, 15), (16, 2), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [1, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16] c6_11_134 = true := rfl

private def c6_11_139 : Cert :=
  decode [1155950673169614848]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11_139 : checkCert 18 6 [(1, 16), (16, 1), (11, 0), (6, 17), (0, 6), (17, 11)] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] c6_11_139 = true := rfl

private def c6_11 : Cert :=
  .C 1 (.cons 1 c6_11_1 (.cons 2 c6_11_2 (.cons 3 c6_11_7 (.cons 4 c6_11_16 (.cons 5 c6_11_30 (.cons 7 c6_11_43 (.cons 8 c6_11_57 (.cons 9 c6_11_73 (.cons 10 c6_11_88 (.cons 12
  c6_11_101 (.cons 13 c6_11_114 (.cons 14 c6_11_127 (.cons 15 c6_11_134 (.cons 16 c6_11_139 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_11 : checkCert 18 6 [(11, 0), (6, 17), (0, 6), (17, 11)] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] c6_11 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_11_1 (checkedCCons h6_11_2 (checkedCCons h6_11_7 (checkedCCons h6_11_16 (checkedCCons h6_11_30 (checkedCCons h6_11_43 (checkedCCons h6_11_57 (checkedCCons h6_11_73
  (checkedCCons h6_11_88 (checkedCCons h6_11_101 (checkedCCons h6_11_114 (checkedCCons h6_11_127 (checkedCCons h6_11_134 (checkedCCons h6_11_139 (by rfl)))))))))))))))

private def c7_7_1 : Cert :=
  decode [1154118461528539136]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_1 : checkCert 18 7 [(1, 1), (16, 16), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_7_1 = true := rfl

private def c7_7_2 : Cert :=
  decode [1154118461528539560, 1154118461528539500, 1154118461528539416, 1153907836332343516, 590908652302612045827]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_2 : checkCert 18 7 [(1, 2), (16, 15), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] c7_7_2 = true := rfl

private def c7_7_7 : Cert :=
  decode [1155880361400928316, 1010003067292352860, 1009862948283351236, 590908651855297908795, 1154118461191225784, 937945473254359316, 1154118461460119720, 590908651889624094775,
  1155880361602254896, 1155880361669363756, 1153977724040183960, 590908652026928826407, 1154118461057138720, 1154118530112094448, 1153626294714433740, 592062735790388547611,
  1154118598563004436, 1153837467183611920, 1153907835927724044, 1081990979378085896, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_7 : checkCert 18 7 [(1, 3), (16, 14), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] c7_7_7 = true := rfl

private def c7_7_28 : Cert :=
  decode [1158134363270352956, 1153626293909127516, 590908651855297906747, 937735053612679440, 1154118736406446308, 1154050635201577164, 1081990913007354008, 590908652302612045879,
  1155880361602254896, 1155880361669363756, 1155880361803581476, 1155880361870690336, 1154118461191225368, 1154118598563004436, 1153837467183611920, 1009933385340223500,
  1081990979378085896, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_28 : checkCert 18 7 [(1, 4), (16, 13), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c7_7_28 = true := rfl

private def c7_7_46 : Cert :=
  decode [1082060661330149436, 1009722278906364252, 1009863016394719428, 590908651855297908795, 937945473254424628, 865887879216562224, 793830285178699820, 1225612899452977188,
  1154118461057138720, 1154118461191225368, 1154118598563004436, 937875791302361104, 1009933385340223500, 1081990979378085896, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_46 : checkCert 18 7 [(1, 5), (16, 12), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c7_7_46 = true := rfl

private def c7_7_61 : Cert :=
  decode [724027309663127612, 1010003067292287032, 937945473254424628, 865887879216562224, 793830285178699820, 1225612899452977188, 724027310132889632, 1225894992569172264,
  1226035317740798112, 627442063241738457115, 867649986188740628, 939707580226668560, 1010003685432295868, 1082060661401452748, 518275935654607065103, 1083822768302524424, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_61 : checkCert 18 7 [(1, 6), (16, 11), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c7_7_61 = true := rfl

private def c7_7_78 : Cert :=
  decode [724027309663127612, 1226035730394972312, 517915682832517171259, 1226035730394972312, 481022194685098068023, 724027309864454192, 724027309931563052, 724027310065780772,
  1225683886202683424, 1225683543074930712, 1225824211843743764, 937945679412854800, 1010003273450717196, 507854527549540360, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_78 : checkCert 18 7 [(1, 8), (16, 9), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] c7_7_78 = true := rfl

private def c7_7_93 : Cert :=
  decode [1082061279201460284, 1010003685163597880, 937946091125735476, 865888497087873072, 793830903050010668, 1226105617497194532, 1225683405636108320, 1225683543074930712,
  1225824211843743764, 937945679412854800, 1226035663686664344, 518023769223473399823, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_93 : checkCert 18 7 [(1, 9), (16, 8), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] c7_7_93 = true := rfl

private def c7_7_107 : Cert :=
  decode [1081990979176759356, 1009933385138896952, 937875791101034548, 865818197063172144, 1153696729494061100, 1154118392203444260, 1225683405636108320, 1225683543074930712,
  1155669255369918484, 937945679412854800, 1010003273450717196, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_107 : checkCert 18 7 [(1, 11), (16, 6), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c7_7_107 = true := rfl

private def c7_7_120 : Cert :=
  decode [1081990979176759356, 1009933385138896952, 937875791101034548, 1153767098238173232, 1153696729494061100, 1154118392203444260, 1225683405636108320, 1155669255437027352,
  1225824211843743764, 937945679412854800, 1010003273450717196, 1082060867488579592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_120 : checkCert 18 7 [(1, 12), (16, 5), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c7_7_120 = true := rfl

private def c7_7_133 : Cert :=
  decode [1081990979176759356, 1009933385138896952, 1153837466982285364, 1153767098238173232, 1153696729494061100, 1155668706419410980, 1082060798840406168, 590908546473812559907,
  1155669255437027352, 1155669255369918484, 937945679077310904, 937946090857496852, 1153978205145792712, 937945679345746088, 590908546336507830291, 1010003273115173304,
  1010003273455763656, 1010003273383608488, 518023769223473403919, 1086076769232424968, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_133 : checkCert 18 7 [(1, 13), (16, 4), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c7_7_133 = true := rfl

private def c7_7_154 : Cert :=
  decode [1081990979176759356, 1153907835726266424, 1153837466982285364, 1153767098238173232, 1155950043957168172, 1154118392203444260, 1082060798769103000, 590908546473812559907,
  1155669255437027352, 1153837466982089052, 1153978204470444228, 444236792928635195415, 1153978204875194564, 481130281076054296595, 1010003273115173304, 1010003687920107708,
  517121676006767202319, 1155669255168591880, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_154 : checkCert 18 7 [(1, 14), (16, 3), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] c7_7_154 = true := rfl

private def c7_7_173 : Cert :=
  decode [1154118392203444864, 1225683405636108868, 1153767098238173608, 1225824211843744108, 1153907835726397720, 1010003273450717404, 1153907835726266648, 1010003273450717404,
  593179770501272178887, 591702658927639410691]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_173 : checkCert 18 7 [(1, 15), (16, 2), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] c7_7_173 = true := rfl

private def c7_7_183 : Cert :=
  decode [723745904358000936, 1226035318079094944, 590908546749495775235]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_183 : checkCert 18 7 [(1, 16), (16, 1), (7, 0), (10, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_7_183 = true := rfl

private def c7_7 : Cert :=
  .C 1 (.cons 1 c7_7_1 (.cons 2 c7_7_2 (.cons 3 c7_7_7 (.cons 4 c7_7_28 (.cons 5 c7_7_46 (.cons 6 c7_7_61 (.cons 8 c7_7_78 (.cons 9 c7_7_93 (.cons 11 c7_7_107 (.cons 12 c7_7_120
  (.cons 13 c7_7_133 (.cons 14 c7_7_154 (.cons 15 c7_7_173 (.cons 16 c7_7_183 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7 : checkCert 18 7 [(7, 0), (10, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] c7_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h7_7_1 (checkedCCons h7_7_2 (checkedCCons h7_7_7 (checkedCCons h7_7_28 (checkedCCons h7_7_46 (checkedCCons h7_7_61 (checkedCCons h7_7_78 (checkedCCons h7_7_93
  (checkedCCons h7_7_107 (checkedCCons h7_7_120 (checkedCCons h7_7_133 (checkedCCons h7_7_154 (checkedCCons h7_7_173 (checkedCCons h7_7_183 (by rfl)))))))))))))))

private def c7_8_1 : Cert :=
  decode [1156372393338865664]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_1 : checkCert 18 7 [(1, 1), (16, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_1 = true := rfl

private def c7_8_2 : Cert :=
  decode [1154118324022476932, 1086006275533705344, 1082060798769102964, 1082060798769496172, 1081990979310977112, 1153978205009412176, 556035276844931493891]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_2 : checkCert 18 7 [(2, 1), (15, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_2 = true := rfl

private def c7_8_9 : Cert :=
  decode [1010003479139385640, 1010003204731240580, 1154118323685229108, 518275689364002441347, 1010003204731568252, 1010003204731240568, 1010003204731240564, 1010003204731240556,
  1009933385273114716, 1009933385273114712, 1153907835860615252, 1153907835860484176, 520295837201538766851]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_9 : checkCert 18 7 [(3, 1), (14, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_9 = true := rfl

private def c7_8_22 : Cert :=
  decode [937945610693640252, 937945816382046576, 937945610626269352, 590908581520879915067, 937945610693640244, 937945610693378096, 937945610693640236, 937945610693378084,
  937945610693378080, 937946091259953176, 937875791235252244, 1153837467116503056, 1153837467116503052, 1153837467116765192, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_22 : checkCert 18 7 [(4, 1), (13, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_22 = true := rfl

private def c7_8_37 : Cert :=
  decode [1225824143124267068, 865888016521494768, 591738687794518689851, 1225824142788723128, 444488713032724121655, 865888016655712304, 1225824143124267052, 1225824143124267044,
  1225824143124267040, 1225824623690842136, 1154118598495895572, 1154118598495895568, 1154118598495895564, 1154118598495895560, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_37 : checkCert 18 7 [(5, 1), (12, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_37 = true := rfl

private def c7_8_52 : Cert :=
  decode [1225753774380154940, 1153978205076521164, 1154118875923677336, 590584639075643297851, 1225753774380286004, 1225753774380154928, 1225753774380154924, 1225753774380154916,
  1225753774380154912, 1226105755070234648, 1154118529776484372, 1154118529776484368, 1154118529776615436, 1154118529776484360, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_52 : checkCert 18 7 [(6, 1), (11, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_52 = true := rfl

private def c7_8_67 : Cert :=
  decode [1225613105611341884, 1154050634798923928, 590908581623858464827, 1225613105611407412, 1225613105611341872, 1225613105611341868, 1225613105611341860, 1225613105611341856,
  1226105617698455576, 1154118392404705300, 1154118392404705296, 1154118392404705292, 1154118392404705288, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_67 : checkCert 18 7 [(7, 1), (10, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_67 = true := rfl

private def c7_8_81 : Cert :=
  decode [1225612899452977212, 1155879743932270648, 1225612899452977204, 1225612899452977200, 1225612899452977196, 1225613517324288036, 1225613517324288032, 1226105617497194520,
  1154118392203444244, 1154118392203444240, 1156372393189967884, 1154118392203444232, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_81 : checkCert 18 7 [(10, 1), (7, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_81 = true := rfl

private def c7_8_94 : Cert :=
  decode [1153696729561169980, 1155950112676382776, 1153696729561169972, 1153696729561169968, 1153696729561169964, 1225613517257179172, 793830353898176544, 793830353898176536,
  793830353898176532, 1156372393122859024, 1154118392136335372, 1154118392136335368, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_94 : checkCert 18 7 [(11, 1), (6, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_94 = true := rfl

private def c7_8_107 : Cert :=
  decode [1153767098305282108, 1153767098305282104, 1153767098305282100, 1153767098305282096, 865818197130281004, 1225613517190070308, 865887947936038944, 865887947936038936,
  865887947936038932, 1154118392069226512, 1154118392069226508, 1154118392069226504, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_107 : checkCert 18 7 [(12, 1), (5, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_107 = true := rfl

private def c7_8_120 : Cert :=
  decode [1153837467049197628, 1153837467049394232, 1153837467049394228, 937875791168143408, 937875791168143404, 1082061279876743320, 481058223481915705383, 937945541973901344,
  937945541973901336, 1154118392538988912, 937804804552982728, 1154118392740315304, 590908616705252005911, 937735053679788304, 1154118736473555172, 480228117490637475859,
  1154118598967492976, 1153977655320707240, 590908616705252003855, 937312841751920648, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_120 : checkCert 18 7 [(13, 1), (4, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_120 = true := rfl

private def c7_8_141 : Cert :=
  decode [1153907835793375292, 1153907835793506360, 1009933385206005812, 1009933385206005808, 1009933385206005804, 1082060798769103000, 517951711629301254183, 1010003136011763744,
  1081850241755513036, 1082061213235478680, 516797663124402475035, 1010003136011763732, 1081850241755513036, 1154118875925774488, 516797663124402475027, 1010003135407784448,
  592062665552909305871, 1009370435789848584, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_141 : checkCert 18 7 [(14, 1), (3, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_141 = true := rfl

private def c7_8_160 : Cert :=
  decode [1153978204537553028, 1081990979243868284, 1081990979243868280, 1081990979243868276, 1081428029827776620, 1082060730049626204, 1081428029827776600, 1154118392739856464,
  555999248047946088451]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_160 : checkCert 18 7 [(15, 1), (2, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_160 = true := rfl

private def c7_8_169 : Cert :=
  decode [1010003203724935392, 1153978204537553100, 1082060797762863264, 590908581933867866115]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_169 : checkCert 18 7 [(16, 1), (1, 16), (8, 0), (9, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_8_169 = true := rfl

private def c7_8 : Cert :=
  .V 1 (.cons 1 c7_8_1 (.cons 2 c7_8_2 (.cons 3 c7_8_9 (.cons 4 c7_8_22 (.cons 5 c7_8_37 (.cons 6 c7_8_52 (.cons 7 c7_8_67 (.cons 10 c7_8_81 (.cons 11 c7_8_94 (.cons 12 c7_8_107
  (.cons 13 c7_8_120 (.cons 14 c7_8_141 (.cons 15 c7_8_160 (.cons 16 c7_8_169 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8 : checkCert 18 7 [(8, 0), (9, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] c7_8 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h7_8_1 (checkedVCons h7_8_2 (checkedVCons h7_8_9 (checkedVCons h7_8_22 (checkedVCons h7_8_37 (checkedVCons h7_8_52 (checkedVCons h7_8_67 (checkedVCons h7_8_81
  (checkedVCons h7_8_94 (checkedVCons h7_8_107 (checkedVCons h7_8_120 (checkedVCons h7_8_141 (checkedVCons h7_8_160 (checkedVCons h7_8_169 (by rfl)))))))))))))))

private def c7_9_1 : Cert :=
  decode [1154118324089585664]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_1 : checkCert 18 7 [(1, 1), (16, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_1 = true := rfl

private def c7_9_2 : Cert :=
  decode [1009440392284209424, 1082061141829615848, 554015093441811190255, 1082061004391121264, 1082060730049626232, 1082060730049626228, 1082061279268569184, 1081990979243868252,
  1153978204537552976, 554015093821915805699]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_2 : checkCert 18 7 [(2, 1), (15, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_2 = true := rfl

private def c7_9_12 : Cert :=
  decode [1010003479072276776, 1010003136011763844, 1010003135407784500, 518275654179630352515, 1010003136012157052, 1010003136011763832, 1010003136012157044, 1010003136011763820,
  1009933385206005852, 1009933385206005848, 1153907835793506388, 1153907835793375312, 520259808404553357315]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_12 : checkCert 18 7 [(3, 1), (14, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_12 = true := rfl

private def c7_9_25 : Cert :=
  decode [937945541974229052, 1153555649079542180, 1154118392741953704, 590620667804077002811, 1153555580360065516, 937945816314937712, 481382165995737583671, 937945541974229040,
  937945541973901356, 937945541973901348, 937945541974229024, 937946091192844312, 937875791168143380, 1153837467049394192, 1153837467049394188, 1153837467049197576, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_25 : checkCert 18 7 [(4, 1), (13, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_25 = true := rfl

private def c7_9_42 : Cert :=
  decode [1225824074404790332, 1153977655320707276, 1153555925970256024, 590620667838268969019, 865887947936301108, 1225824074404790320, 1225824074404790316, 1225824074404790308,
  865887947936301088, 1225824623623733272, 1154118598428786708, 1154118598428786704, 1154118598428786700, 649714959664021512, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_42 : checkCert 18 7 [(5, 1), (12, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_42 = true := rfl

private def c7_9_57 : Cert :=
  decode [1225753705660678204, 1155809992925251640, 1225753705660874804, 1225753705660678192, 1225753705660678188, 1225753705660678180, 1225753705660874784, 1226105755003125784,
  1154118529709375508, 1154118529709375504, 1154118529709572108, 1154118529709572104, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_57 : checkCert 18 7 [(6, 1), (11, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_57 = true := rfl

private def c7_9_70 : Cert :=
  decode [1153555992005836860, 1155809992992360504, 1225683336916697140, 1225683336916566064, 1225683336916566060, 1225683336916566052, 1225683336916697120, 1226105686283714584,
  1154118460989964308, 1154118460989964304, 1154118460989964300, 649715097102974984, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_70 : checkCert 18 7 [(7, 1), (10, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_70 = true := rfl

private def c7_9_83 : Cert :=
  decode [1153555511640588348, 1155809512627046456, 1225542530708865076, 1225542530708865072, 1225542530708865068, 1225543148580175908, 1225543148580175904, 1226105548777783320,
  1154118323484033044, 1154118323484033040, 1082060798366449868, 590908581623858464783, 1154118323484033032, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_83 : checkCert 18 7 [(10, 1), (7, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_83 = true := rfl

private def c7_9_97 : Cert :=
  decode [1153696180409335868, 1155950181395859512, 1153696180409335860, 1153696180409335856, 1153696180409335852, 793268022420045860, 793268022420045856, 793268022420045848,
  793268022420045844, 1154118875923677388, 1081990979715661976, 406153227479130574867, 1154118323416924172, 793268022420045832, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_97 : checkCert 18 7 [(11, 1), (6, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_97 = true := rfl

private def c7_9_112 : Cert :=
  decode [1153766549153447996, 1153766549153447992, 1153766549153447988, 1153766549153447984, 865817647978446892, 865325616457908260, 865325616457908256, 865325616457908248,
  1154118667148198184, 1081708955115520200, 1154118324020904104, 444200764131549124631, 1154118323349815312, 1154118323349815308, 865325616457908232, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_112 : checkCert 18 7 [(12, 1), (5, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_112 = true := rfl

private def c7_9_128 : Cert :=
  decode [1153836917897822268, 1153836917897560120, 1153836917897560116, 937875242016309296, 937875242016309292, 937383210495770660, 937383210495770656, 1081779873619509452,
  1082061279876743320, 479940203773968781339, 937383210495770644, 1154118323282706448, 1154118323282706444, 937383210496032776, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_128 : checkCert 18 7 [(13, 1), (4, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_128 = true := rfl

private def c7_9_143 : Cert :=
  decode [1153907835860484156, 1153907286641672248, 1009932836054171700, 1009932836054171696, 1009932836054171692, 1009440804533633060, 1009440804533633056, 1009440804533633048,
  1009440804533633044, 1081990979852042392, 520295737145980618771, 1009440804198089196, 1154118805125922984, 516833691921220112399, 1009440804533633032, 1073153]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_143 : checkCert 18 7 [(14, 1), (3, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_143 = true := rfl

private def c7_9_159 : Cert :=
  decode [1153978204604661892, 1081990430092034168, 1081990430092034164, 1081498398571495532, 1081498398571495520, 1081498398571495516, 1154118324020379728, 556035276844931495939]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_159 : checkCert 18 7 [(15, 1), (2, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_159 = true := rfl

private def c7_9_167 : Cert :=
  decode [1155809993141258240]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9_167 : checkCert 18 7 [(16, 1), (1, 16), (9, 0), (8, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_9_167 = true := rfl

private def c7_9 : Cert :=
  .V 1 (.cons 1 c7_9_1 (.cons 2 c7_9_2 (.cons 3 c7_9_12 (.cons 4 c7_9_25 (.cons 5 c7_9_42 (.cons 6 c7_9_57 (.cons 7 c7_9_70 (.cons 10 c7_9_83 (.cons 11 c7_9_97 (.cons 12 c7_9_112
  (.cons 13 c7_9_128 (.cons 14 c7_9_143 (.cons 15 c7_9_159 (.cons 16 c7_9_167 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_9 : checkCert 18 7 [(9, 0), (8, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] c7_9 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h7_9_1 (checkedVCons h7_9_2 (checkedVCons h7_9_12 (checkedVCons h7_9_25 (checkedVCons h7_9_42 (checkedVCons h7_9_57 (checkedVCons h7_9_70 (checkedVCons h7_9_83
  (checkedVCons h7_9_97 (checkedVCons h7_9_112 (checkedVCons h7_9_128 (checkedVCons h7_9_143 (checkedVCons h7_9_159 (checkedVCons h7_9_167 (by rfl)))))))))))))))

private def c7_10_1 : Cert :=
  decode [1154118875386806272]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_1 : checkCert 18 7 [(1, 1), (16, 16), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_10_1 = true := rfl

private def c7_10_2 : Cert :=
  decode [721772828579857024, 1154118392203444804, 721351165870473712, 1154118529642267060, 865395985202086312, 1154118598361678188, 1153978204471034012, 590908864198044825603]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_2 : checkCert 18 7 [(1, 2), (16, 15), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] c7_10_2 = true := rfl

private def c7_10_10 : Cert :=
  decode [1156372255415601212, 1011765174335637560, 1154050085579981004, 1153978137898451096, 590908546336407162935, 1156372255616927792, 1156372255684036652, 1009511173277810964,
  592062594978912667687, 1156372255885363232, 1156372530628790296, 1156021099225024532, 1156091467968808976, 1153907769154273292, 1081990979177283592, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_10 : checkCert 18 7 [(1, 3), (16, 14), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] c7_10_10 = true := rfl

private def c7_10_26 : Cert :=
  decode [1081568767316000828, 1154118875923677388, 1154118875925774488, 516869720718373294139, 1154118944712360208, 1154118736406446308, 590908899692728291383, 1156372255616927792,
  1156372255684036652, 1156372255818254372, 1156372255885363232, 1154118529642266648, 1154118598361677844, 1153837466982285328, 1009933385138896908, 1081990979176759304, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_26 : checkCert 18 7 [(1, 4), (16, 13), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c7_10_26 = true := rfl

private def c7_10_43 : Cert :=
  decode [1081568767315673148, 1009511173277810744, 937453579239948340, 865395985202085936, 1081639136131154124, 1082061279740362904, 590908546405126639663, 721772828579856420,
  1154118392203444256, 1154118529642266648, 1154118598361677844, 937875791101034512, 1009933385138896908, 1081990979176759304, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_43 : checkCert 18 7 [(1, 5), (16, 12), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c7_10_43 = true := rfl

private def c7_10_58 : Cert :=
  decode [1081568767315673148, 1009511173277810744, 937453579239948340, 1081709504875331788, 1082061281684422808, 443082744423535087667, 721351165870473260, 721772828579856420,
  1226105617497194528, 1226105754936016920, 1225824623556624404, 937946091125735440, 1010003685163597836, 1082061279201460232, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_58 : checkCert 18 7 [(1, 6), (16, 11), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c7_10_58 = true := rfl

private def c7_10_73 : Cert :=
  decode [1081568767315673148, 1009511173278072988, 518023769223339182139, 937453579239948340, 865395985202085936, 721351165870473260, 721772828579856420, 1226105617497194528,
  1225754254812512280, 1225824623556624404, 937946091125735440, 1010003685163597836, 1082061279201460232, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_73 : checkCert 18 7 [(1, 8), (16, 9), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] c7_10_73 = true := rfl

private def c7_10_87 : Cert :=
  decode [1081568767316000828, 1009511173277810744, 937453579239948340, 865395985202085936, 721351165870473260, 721773309146431524, 1081568767386976460, 1082061279335678104,
  369547934248579633187, 723957009906862104, 723957009839753236, 1081568767386976460, 1081779873548206232, 369547934111140679699, 1010003685163532444, 518275618958751041551,
  1082060661330673672, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_87 : checkCert 18 7 [(1, 9), (16, 8), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] c7_10_87 = true := rfl

private def c7_10_105 : Cert :=
  decode [1081568698663632956, 1011765105611966520, 939707511574300724, 867649917536241712, 723605098204694572, 723956460889245732, 1225612899452977184, 1225753636941201432,
  1225824005685313556, 937945473254424592, 1010003067292286988, 1082060661330673672, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_105 : checkCert 18 7 [(1, 11), (16, 6), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16] c7_10_105 = true := rfl

private def c7_10_118 : Cert :=
  decode [1081990498811510844, 1009932904773648440, 937875310735786036, 1153766617872924720, 1153625949104111660, 1153626360884232228, 1225612899452977184, 1225753636941201432,
  1225824005685313556, 937945473254424592, 1081990979782770892, 1154118805125922968, 517121570453885816847, 1082060661330149384, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_118 : checkCert 18 7 [(1, 12), (16, 5), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 15, 16] c7_10_118 = true := rfl

private def c7_10_133 : Cert :=
  decode [1081990498811510844, 1009932904773648440, 1153836986617036852, 1153766617872924720, 1153625949104111660, 1155879812651747364, 1081990979852042444, 1153980337458577560,
  590656696738333593635, 1155880361669363736, 1155880361602254868, 940199474240948240, 1010003479005167912, 590656696566769780751, 1082060661330673672, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_133 : checkCert 18 7 [(1, 13), (16, 4), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 16] c7_10_133 = true := rfl

private def c7_10_149 : Cert :=
  decode [1081990498811510844, 1153907355361148984, 1153836986617036852, 1153766617872924720, 1155879950090635308, 1153626360884232228, 1153907355361149204, 591810745243500808227,
  1155880361669363736, 1153977724040184012, 1154118875923677336, 590656696635254378519, 1153978204875194564, 481382130811566819347, 1012257067880351756, 1155880361400928264, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_149 : checkCert 18 7 [(1, 14), (16, 3), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16] c7_10_149 = true := rfl

private def c7_10_166 : Cert :=
  decode [1153626360817058372, 1153625949104112112, 1153766617872925096, 1225824005685313900, 1153907355361018136, 1153907355361018136, 591810675183927167175, 591810745318595637251]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_166 : checkCert 18 7 [(1, 15), (16, 2), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16] c7_10_166 = true := rfl

private def c7_10_174 : Cert :=
  decode [1155880306572986368]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10_174 : checkCert 18 7 [(1, 16), (16, 1), (10, 0), (7, 17), (0, 7), (17, 10)] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15] c7_10_174 = true := rfl

private def c7_10 : Cert :=
  .C 1 (.cons 1 c7_10_1 (.cons 2 c7_10_2 (.cons 3 c7_10_10 (.cons 4 c7_10_26 (.cons 5 c7_10_43 (.cons 6 c7_10_58 (.cons 8 c7_10_73 (.cons 9 c7_10_87 (.cons 11 c7_10_105 (.cons 12
  c7_10_118 (.cons 13 c7_10_133 (.cons 14 c7_10_149 (.cons 15 c7_10_166 (.cons 16 c7_10_174 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_10 : checkCert 18 7 [(10, 0), (7, 17), (0, 7), (17, 10)] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16] c7_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h7_10_1 (checkedCCons h7_10_2 (checkedCCons h7_10_10 (checkedCCons h7_10_26 (checkedCCons h7_10_43 (checkedCCons h7_10_58 (checkedCCons h7_10_73 (checkedCCons
  h7_10_87 (checkedCCons h7_10_105 (checkedCCons h7_10_118 (checkedCCons h7_10_133 (checkedCCons h7_10_149 (checkedCCons h7_10_166 (checkedCCons h7_10_174 (by rfl)))))))))))))))

private def c8_8_1 : Cert :=
  decode [1154118392809062400]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_1 : checkCert 18 8 [(1, 1), (16, 16), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] c8_8_1 = true := rfl

private def c8_8_2 : Cert :=
  decode [1154118392809062968, 1154118392876171688, 1154118392876171628, 1154118876059992416, 1153837401083281700, 1153555994691829968, 1153977655320707220, 590908617152599701507]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_2 : checkCert 18 8 [(1, 2), (16, 15), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] c8_8_2 = true := rfl

private def c8_8_10 : Cert :=
  decode [1153977655320707224, 590908616808230554171, 1155809992858143144, 1153767098372391276, 1155809856224495780, 590908617152599689571, 1153837467116503332, 1153555994624721044,
  591954860742760466659, 1153555994691830052, 591992015377811900623, 590908864542715951107]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_10 : checkCert 18 8 [(1, 3), (16, 14), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] c8_8_10 = true := rfl

private def c8_8_22 : Cert :=
  decode [1085936031343644732, 1010003135676219884, 1154118805193031844, 591774716274649600059, 1154118598496420208, 1154118805193031844, 590908616705252003895, 1155809992858142768,
  1153907836399452384, 1154118944643154124, 1153978205143629980, 590908616773904373807, 1155809992992360488, 1154118392404705308, 1154118529776484376, 1153767098372390932,
  1153837467116503056, 1009933385273114636, 1081990979849879560, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_22 : checkCert 18 8 [(1, 4), (16, 13), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c8_8_22 = true := rfl

private def c8_8_42 : Cert :=
  decode [1155809992656816188, 1010003135676219884, 1153978204202467488, 591774716274649600059, 1154118598496420208, 937805422423965892, 590908616705252003895, 1154118529508180408,
  1154118804386087080, 448780651045478993971, 1155809992925251628, 1155809992992360488, 1154118392404705308, 1154118529776484376, 1153767098372390932, 937875791235252240,
  1009933385273114636, 1081990979310977032, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_42 : checkCert 18 8 [(1, 5), (16, 12), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c8_8_42 = true := rfl

private def c8_8_61 : Cert :=
  decode [1082060730049626172, 1010003135676219884, 1226035801194823836, 520259808404553338939, 1226106169936904396, 1226106169939001496, 480228117490637475895, 651899415801890864,
  651899415868999724, 651899415936108584, 1154118392404705308, 1154118529776484376, 865818197197389844, 937875791235252240, 1009933385273114636, 1082061279874580488, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_61 : checkCert 18 8 [(1, 6), (16, 11), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c8_8_61 = true := rfl

private def c8_8_78 : Cert :=
  decode [651969715625265212, 1226178529467629772, 1226035801125617816, 517121605638023024699, 1226178598187106508, 1226035801194823832, 480228117490637475895, 651969715826591792,
  651969715893700652, 651969715960809512, 1226178598187106508, 1226035801194823832, 627478092073083605023, 795522023406700568, 867579617444628500, 939637211482556432,
  1011694805520484364, 1083752399558412296, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_78 : checkCert 18 8 [(1, 7), (16, 10), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] c8_8_78 = true := rfl

private def c8_8_97 : Cert :=
  decode [1082061279268569148, 1081850107002945740, 1009932767200477336, 517121886838121828411, 1081779804291858636, 937875173162614936, 480228398690736279607, 1081709435547680972,
  1081498329923322008, 443334910543350730803, 1081498329923322008, 333808143037451208751, 1081498329248039064, 627514120870102566955, 1225613105611341852, 1225753774380154904,
  865888016655515668, 937945610693378064, 1081849692536570008, 517987740426487990287, 1082060798769102856, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_97 : checkCert 18 8 [(1, 10), (16, 7), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] c8_8_97 = true := rfl

private def c8_8_119 : Cert :=
  decode [1082061279874580540, 1081850242361524428, 1010003756567298200, 517085893225474953275, 1226106170006110412, 1226106169939001496, 480192405078089404471, 1082061279874580684,
  1226106169939001496, 443298916930703855667, 1153696729561170432, 1153696729561170092, 627766359043128430639, 1226106032497950872, 627514120870102566955, 1225613105611341852,
  1225753774380154904, 865888016655515668, 937735053746897120, 1081990361376751820, 1081779873078444188, 481094252279068891155, 1010003204731240460, 1082060798769102856, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_119 : checkCert 18 8 [(1, 11), (16, 6), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c8_8_119 = true := rfl

private def c8_8_144 : Cert :=
  decode [1081990979849879612, 1009933385811951672, 1082061350674432204, 1226178600334590104, 480192405078089404471, 1153767098305282488, 1153767098305282216, 590908899692728291379,
  1153696385963721124, 1153696729561170088, 590908899692728291375, 1081990361376751820, 1081497711448031384, 590908652026861719595, 1225613105611341852, 1225753774380154904,
  865888016319971768, 865888016588406952, 590908899692728291351, 937945610693378064, 1010003204731240460, 1082060798769102856, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_144 : checkCert 18 8 [(1, 12), (16, 5), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c8_8_144 = true := rfl

private def c8_8_167 : Cert :=
  decode [1081990979782770892, 1153980337458577560, 590908652026861720123, 1081990981930254540, 1154121006296662168, 590908581623858467327, 1081990981930254540, 1154121006296662168,
  591738687580743406007, 1081990981863145532, 1009933385811951672, 1153837467655274548, 1153696729561169964, 1154118460989964328, 1225824142721744924, 1225753980068823064,
  937945816382046224, 1010003410419908620, 1153980406178054152, 1069426, 1081990981863145680, 1153980406178054292, 591918515284446548319, 1009933385811951672, 1153837467655274548,
  1154118599034601520, 1153696729561169964, 1154118460989964328, 1154118944643153948, 795521886034855960, 865888428502614036, 937946022540476432, 1010003617048035340, 1069222,
  1086006275533705364, 590908899692728301571]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_167 : checkCert 18 8 [(1, 13), (16, 4), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c8_8_167 = true := rfl

private def c8_8_203 : Cert :=
  decode [1081990979243868220, 1153907836399452216, 1153978205143630028, 595380660529163929655, 1165036484836272176, 1153978205143630028, 1154118944643154072, 591846457690408620079,
  1153978205009412300, 1154118324020379800, 590908652026861719595, 1153978205143630028, 1154118944643154072, 590908581623858466847, 1009580992266174688, 1154118805193031868,
  590908581968227602459, 865888016655450408, 1154118805193031868, 590908581968227602455, 937945816382046576, 1154118805193031868, 590908581968227602451, 1153978205143630028,
  520295737145980618767, 1155739623912704008, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_203 : checkCert 18 8 [(1, 14), (16, 3), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] c8_8_203 = true := rfl

private def c8_8_230 : Cert :=
  decode [1154118460989964856, 1154118324156694952, 1153836849179984224, 1154118324156694820, 1153907217924161816, 1154118324156694748, 1154050774922231956, 590908581968227612675]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_230 : checkCert 18 8 [(1, 15), (16, 2), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] c8_8_230 = true := rfl

private def c8_8_238 : Cert :=
  decode [1153485625947652248, 590584605369545263107]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8_238 : checkCert 18 8 [(1, 16), (16, 1), (8, 0), (9, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] c8_8_238 = true := rfl

private def c8_8 : Cert :=
  .C 1 (.cons 1 c8_8_1 (.cons 2 c8_8_2 (.cons 3 c8_8_10 (.cons 4 c8_8_22 (.cons 5 c8_8_42 (.cons 6 c8_8_61 (.cons 7 c8_8_78 (.cons 10 c8_8_97 (.cons 11 c8_8_119 (.cons 12 c8_8_144
  (.cons 13 c8_8_167 (.cons 14 c8_8_203 (.cons 15 c8_8_230 (.cons 16 c8_8_238 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_8 : checkCert 18 8 [(8, 0), (9, 17), (0, 8), (17, 9)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] c8_8 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h8_8_1 (checkedCCons h8_8_2 (checkedCCons h8_8_10 (checkedCCons h8_8_22 (checkedCCons h8_8_42 (checkedCCons h8_8_61 (checkedCCons h8_8_78 (checkedCCons h8_8_97
  (checkedCCons h8_8_119 (checkedCCons h8_8_144 (checkedCCons h8_8_167 (checkedCCons h8_8_203 (checkedCCons h8_8_230 (checkedCCons h8_8_238 (by rfl)))))))))))))))

private def c8_9_1 : Cert :=
  decode [1154118876059992064]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_1 : checkCert 18 8 [(1, 1), (16, 16), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] c8_9_1 = true := rfl

private def c8_9_2 : Cert :=
  decode [1154118460989964796, 1154118324156695024, 1154118324156694964, 1154118324156694952, 1154118324156694892, 1153485625947652304, 1153978205143629972, 590908581968227612675]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_2 : checkCert 18 8 [(1, 2), (16, 15), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] c8_9_2 = true := rfl

private def c8_9_10 : Cert :=
  decode [1155739623912704060, 1011694805591459896, 1154118323282706484, 1154118323349815344, 1009580992266174740, 1154118805193031848, 590908581968227602479, 1154118323484033064,
  1154118460989964316, 1153696729561366552, 1153767098305282068, 1153837467049394192, 1153907836399452172, 1081990979243868168, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_10 : checkCert 18 8 [(1, 3), (16, 14), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] c8_9_10 = true := rfl

private def c8_9_25 : Cert :=
  decode [1081498398571888700, 1009440804533960760, 937383210496032820, 1153837467049722152, 1154118805193031844, 444200764131649785907, 793268022420176940, 649223203088498728,
  1154118460989964316, 1154118529709375512, 1153767098305282068, 1153837467049394192, 1009933385206005772, 1081990979849879560, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_25 : checkCert 18 8 [(1, 4), (16, 13), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c8_9_25 = true := rfl

private def c8_9_40 : Cert :=
  decode [1081498398571888700, 1009440804533960760, 937594316258541988, 937805422491074756, 590908581520879915063, 865325616458104880, 793268022420176940, 649223203088498728,
  1154118460989964316, 1154118529709375512, 1153767098305282068, 937875791168143376, 1009933385206005772, 1081990979243868168, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_40 : checkCert 18 8 [(1, 5), (16, 12), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c8_9_40 = true := rfl

private def c8_9_55 : Cert :=
  decode [1082060798769102908, 1226106169936904396, 1082061279874580632, 517121640822395113531, 937383210496032820, 865325616458104880, 793268022420176940, 649223203088498728,
  1154118460989964316, 1154118529709375512, 865818197130280980, 937875791168143376, 1009933385206005772, 1082061279874580488, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_55 : checkCert 18 8 [(1, 6), (16, 11), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c8_9_55 = true := rfl

private def c8_9_70 : Cert :=
  decode [1082060798769102908, 1009440804533960760, 937383210496032820, 865325616458104880, 793268022420176940, 649223203088498728, 1226105686283714588, 1225754254879621144,
  865888497154981908, 937946091192844304, 1010003685230706700, 1082061279268569096, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_70 : checkCert 18 8 [(1, 7), (16, 10), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] c8_9_70 = true := rfl

private def c8_9_83 : Cert :=
  decode [1081498329919520828, 1009440735881592888, 937383141843664948, 865325547805737008, 793267953767809068, 651477135422654504, 1225683336916566044, 1225753705660678168,
  865887947936038932, 937945541973901328, 1010003136011763724, 1082060730050084872, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_83 : checkCert 18 8 [(1, 10), (16, 7), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16] c8_9_83 = true := rfl

private def c8_9_96 : Cert :=
  decode [1082061279874580540, 1009932836054499384, 937875242016571444, 865817647978643504, 795521954754332716, 1153555511640588328, 1225683336916566044, 1225753705660678168,
  865887947936038932, 937945541973901328, 1010003136012156940, 1082060730049626120, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_96 : checkCert 18 8 [(1, 11), (16, 6), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 16] c8_9_96 = true := rfl

private def c8_9_109 : Cert :=
  decode [1081990979310977084, 1009933385811951672, 937875242016571444, 868071648965167152, 1153696180409466924, 1153555511640588328, 1225683336916566044, 1225753705660678168,
  865887947936038932, 937945541974229008, 1010003136011763724, 1082060730049626120, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_109 : checkCert 18 8 [(1, 12), (16, 5), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 4, 6, 7, 10, 11, 13, 14, 15, 16] c8_9_109 = true := rfl

private def c8_9_122 : Cert :=
  decode [1081990979310977084, 1009932836054499384, 940129243003095092, 1153766549153644592, 1153696180409466924, 1153555511640588328, 1153555992005836828, 1153555991938727960,
  1153555991871619092, 1153555649079542180, 937946022473367716, 590908899692728291347, 1010003410352800112, 520259808404553336847, 1154121074946933248, 590908829358343849995,
  1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_122 : checkCert 18 8 [(1, 13), (16, 4), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16] c8_9_122 = true := rfl

private def c8_9_139 : Cert :=
  decode [1081990979310977084, 1153907836399452216, 1153836917897822260, 1153766549153644592, 1153696180409466924, 1153555511640588328, 1153555992005836828, 1153555991938727960,
  1155809992858142740, 1153555855237972160, 590908617152599689235, 1012257136532719628, 1155809992656816136, 1073154]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_139 : checkCert 18 8 [(1, 14), (16, 3), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16] c8_9_139 = true := rfl

private def c8_9_153 : Cert :=
  decode [1153555992005837308, 1154118392876171688, 1154118392876171628, 1153837467655274848, 1154118944643154076, 590908864542715939111, 1153977655320707280, 1153555926106570900,
  590908617152599701507]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_153 : checkCert 18 8 [(1, 15), (16, 2), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16] c8_9_153 = true := rfl

private def c8_9_162 : Cert :=
  decode [1155809939454167040]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9_162 : checkCert 18 8 [(1, 16), (16, 1), (9, 0), (8, 17), (0, 8), (17, 9)] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] [2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15] c8_9_162 = true := rfl

private def c8_9 : Cert :=
  .C 1 (.cons 1 c8_9_1 (.cons 2 c8_9_2 (.cons 3 c8_9_10 (.cons 4 c8_9_25 (.cons 5 c8_9_40 (.cons 6 c8_9_55 (.cons 7 c8_9_70 (.cons 10 c8_9_83 (.cons 11 c8_9_96 (.cons 12 c8_9_109
  (.cons 13 c8_9_122 (.cons 14 c8_9_139 (.cons 15 c8_9_153 (.cons 16 c8_9_162 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h8_9 : checkCert 18 8 [(9, 0), (8, 17), (0, 8), (17, 9)] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16] c8_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h8_9_1 (checkedCCons h8_9_2 (checkedCCons h8_9_10 (checkedCCons h8_9_25 (checkedCCons h8_9_40 (checkedCCons h8_9_55 (checkedCCons h8_9_70 (checkedCCons h8_9_83
  (checkedCCons h8_9_96 (checkedCCons h8_9_109 (checkedCCons h8_9_122 (checkedCCons h8_9_139 (checkedCCons h8_9_153 (checkedCCons h8_9_162 (by rfl)))))))))))))))
private lemma solve_v0_inv0 (a z : Nat) (hz : z < 18) (cert : Cert)
    (check : checkCert 18 a [(z, 0), (17-z, 17), (0, a), (17, 17-a)]
      (((List.range 18).filter (fun x => x != 0 && x != 17)).filter (fun x => x != z && x != 17-z))
      (((List.range 18).filter (fun x => x != a && x != 17-a)).filter (fun x => x != 0 && x != 17))
      cert = true)
    (σ : Equiv.Perm (Fin 18)) (hsym : CentralSym 18 σ)
    (h0 : (σ 0).val = a) (hzero : (σ⁻¹ 0).val = z)
    (hd4 : a ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 17-a) : HasGoodSwap 18 σ := by
  have hpre : σ⁻¹ 0 = ⟨z, hz⟩ := Fin.ext hzero
  have hσz : (σ ⟨z,hz⟩).val = 0 := by
    rw [← hpre]
    simp
  exact checkCert_sound 18 a ⟨9,rfl⟩ σ hsym (by omega) hd4 _ _ _ cert
    (matches_step hsym (matches_init (by omega) hsym h0) hz hσz) check

private lemma solve_a1 (σ : Equiv.Perm (Fin 18)) (hsym : CentralSym 18 σ)
    (h0 : (σ 0).val = 1) (hd4 : 1 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 16) : HasGoodSwap 18 σ := by
  have hcases : (σ⁻¹ 0).val = 1 ∨ (σ⁻¹ 0).val = 2 ∨ (σ⁻¹ 0).val = 3 ∨ (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 ∨ (σ⁻¹ 0).val = 14 ∨ (σ⁻¹ 0).val = 15 ∨ (σ⁻¹ 0).val = 16 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 1 1 (by decide) c1_1 h1_1 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 2 (by decide) c1_2 h1_2 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 3 (by decide) c1_3 h1_3 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 4 (by decide) c1_4 h1_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 5 (by decide) c1_5 h1_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 6 (by decide) c1_6 h1_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 7 (by decide) c1_7 h1_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 8 (by decide) c1_8 h1_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 9 (by decide) c1_9 h1_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 10 (by decide) c1_10 h1_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 11 (by decide) c1_11 h1_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 12 (by decide) c1_12 h1_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 13 (by decide) c1_13 h1_13 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 14 (by decide) c1_14 h1_14 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 15 (by decide) c1_15 h1_15 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 16 (by decide) c1_16 h1_16 σ hsym h0 hz hd4

private lemma solve_a2 (σ : Equiv.Perm (Fin 18)) (hsym : CentralSym 18 σ)
    (h0 : (σ 0).val = 2) (hd4 : 2 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 15) : HasGoodSwap 18 σ := by
  have hcases : (σ⁻¹ 0).val = 2 ∨ (σ⁻¹ 0).val = 3 ∨ (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 ∨ (σ⁻¹ 0).val = 14 ∨ (σ⁻¹ 0).val = 15 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 2 2 (by decide) c2_2 h2_2 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 3 (by decide) c2_3 h2_3 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 4 (by decide) c2_4 h2_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 5 (by decide) c2_5 h2_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 6 (by decide) c2_6 h2_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 7 (by decide) c2_7 h2_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 8 (by decide) c2_8 h2_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 9 (by decide) c2_9 h2_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 10 (by decide) c2_10 h2_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 11 (by decide) c2_11 h2_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 12 (by decide) c2_12 h2_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 13 (by decide) c2_13 h2_13 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 14 (by decide) c2_14 h2_14 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 15 (by decide) c2_15 h2_15 σ hsym h0 hz hd4

private lemma solve_a3 (σ : Equiv.Perm (Fin 18)) (hsym : CentralSym 18 σ)
    (h0 : (σ 0).val = 3) (hd4 : 3 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 14) : HasGoodSwap 18 σ := by
  have hcases : (σ⁻¹ 0).val = 3 ∨ (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 ∨ (σ⁻¹ 0).val = 14 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 3 3 (by decide) c3_3 h3_3 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 4 (by decide) c3_4 h3_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 5 (by decide) c3_5 h3_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 6 (by decide) c3_6 h3_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 7 (by decide) c3_7 h3_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 8 (by decide) c3_8 h3_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 9 (by decide) c3_9 h3_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 10 (by decide) c3_10 h3_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 11 (by decide) c3_11 h3_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 12 (by decide) c3_12 h3_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 13 (by decide) c3_13 h3_13 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 14 (by decide) c3_14 h3_14 σ hsym h0 hz hd4

private lemma solve_a4 (σ : Equiv.Perm (Fin 18)) (hsym : CentralSym 18 σ)
    (h0 : (σ 0).val = 4) (hd4 : 4 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 13) : HasGoodSwap 18 σ := by
  have hcases : (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 4 4 (by decide) c4_4 h4_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 5 (by decide) c4_5 h4_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 6 (by decide) c4_6 h4_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 7 (by decide) c4_7 h4_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 8 (by decide) c4_8 h4_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 9 (by decide) c4_9 h4_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 10 (by decide) c4_10 h4_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 11 (by decide) c4_11 h4_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 12 (by decide) c4_12 h4_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 13 (by decide) c4_13 h4_13 σ hsym h0 hz hd4

private lemma solve_a5 (σ : Equiv.Perm (Fin 18)) (hsym : CentralSym 18 σ)
    (h0 : (σ 0).val = 5) (hd4 : 5 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 12) : HasGoodSwap 18 σ := by
  have hcases : (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 5 5 (by decide) c5_5 h5_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 6 (by decide) c5_6 h5_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 7 (by decide) c5_7 h5_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 8 (by decide) c5_8 h5_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 9 (by decide) c5_9 h5_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 10 (by decide) c5_10 h5_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 11 (by decide) c5_11 h5_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 12 (by decide) c5_12 h5_12 σ hsym h0 hz hd4

private lemma solve_a6 (σ : Equiv.Perm (Fin 18)) (hsym : CentralSym 18 σ)
    (h0 : (σ 0).val = 6) (hd4 : 6 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 11) : HasGoodSwap 18 σ := by
  have hcases : (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 6 6 (by decide) c6_6 h6_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 7 (by decide) c6_7 h6_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 8 (by decide) c6_8 h6_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 9 (by decide) c6_9 h6_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 10 (by decide) c6_10 h6_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 11 (by decide) c6_11 h6_11 σ hsym h0 hz hd4

private lemma solve_a7 (σ : Equiv.Perm (Fin 18)) (hsym : CentralSym 18 σ)
    (h0 : (σ 0).val = 7) (hd4 : 7 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 10) : HasGoodSwap 18 σ := by
  have hcases : (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 := by omega
  rcases hcases with hz | hz | hz | hz
  · exact solve_v0_inv0 7 7 (by decide) c7_7 h7_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 7 8 (by decide) c7_8 h7_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 7 9 (by decide) c7_9 h7_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 7 10 (by decide) c7_10 h7_10 σ hsym h0 hz hd4

private lemma solve_a8 (σ : Equiv.Perm (Fin 18)) (hsym : CentralSym 18 σ)
    (h0 : (σ 0).val = 8) (hd4 : 8 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 9) : HasGoodSwap 18 σ := by
  have hcases : (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 := by omega
  rcases hcases with hz | hz
  · exact solve_v0_inv0 8 8 (by decide) c8_8 h8_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 8 9 (by decide) c8_9 h8_9 σ hsym h0 hz hd4

private lemma solve_18 (σ : Equiv.Perm (Fin 18))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ) : HasGoodSwap 18 σ := by
  apply wlog_d4 (by omega) ⟨9, rfl⟩ σ hsym
  intro τ ht hlt hd1 hd2
  change (τ 0).val < 9 at hlt
  change (τ 0).val ≤ (τ⁻¹ 0).val at hd1
  change (τ⁻¹ 0).val ≤ 17 - (τ 0).val at hd2
  have hcases : (τ 0).val = 0 ∨ (τ 0).val = 1 ∨ (τ 0).val = 2 ∨ (τ 0).val = 3 ∨ (τ 0).val = 4 ∨ (τ 0).val = 5 ∨ (τ 0).val = 6 ∨ (τ 0).val = 7 ∨ (τ 0).val = 8 := by omega
  rcases hcases with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact solve_v0 18 0 ⟨9,rfl⟩ (by omega) c0_0 h0_0 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a1 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a2 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a3 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a4 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a5 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a6 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a7 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a8 τ ht h0 ⟨by omega, by omega⟩

end Swap18

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro n heven h18 h19 σ hsym
  obtain ⟨m, rfl⟩ := heven
  have hm : m = 9 := by omega
  subst m
  exact Swap18.solve_18 σ hsym
